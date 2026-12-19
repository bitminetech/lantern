#!/usr/bin/env python3
"""Bind the slot and epoch capacity table, code and status-checked callers."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
import check_node_store_slot_linked as slot
from check_get_seed_linked import function_image, profiles, signed_call, sign_extend
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader, readonly_mappings
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses

from check_sha256_at_linked import patch_local
from functools import cache
import struct

LEAF = "lantern_slots_room"
FORKS = tuple(ac.FORKS)


from check_beacon_state_copy_size_linked import descriptor, check_status


def address(isa, read, pc):
    if isa == "x86_64":
        ac.require(read(pc, 3).hex() == "4c8d15", "expected LEA r10")
        return pc + 7 + struct.unpack("<i", read(pc+3, 4))[0]
    hi, lo = struct.unpack("<II", read(pc, 8))
    if isa == "riscv64":
        ac.require(hi & 0xfff == 0x797 and lo & 0xfffff == 0x78793, "expected AUIPC/ADDI a5")
        return pc + sign_extend(hi & 0xfffff000, 32) + sign_extend(lo >> 20, 12)
    ac.require(hi & 0x9f00001f == 0x90000005 and lo & 0xffc003ff == 0x910000a5,
               "expected ADRP/ADD x5")
    pages = sign_extend(((hi >> 5 & 0x7ffff) << 2) | (hi >> 29 & 3), 21)
    return (pc & ~4095) + pages*4096 + (lo >> 10 & 4095)


def table_bytes(preset, fork):
    _, rows = descriptor(preset, fork)
    index = FORKS.index(fork)
    main = preset == "mainnet"
    slots = 32 if main else 8
    sync = 512 if main else 32
    data = [5 if main else 3, 13 if main else 6]

    def append(i, count):
        field, stride = rows[i][:2]
        end = rows[i+1][0] if i+1 < len(rows) else 0
        data.extend([field, end, stride, stride*count, (2**64-1)//(stride*count)])

    append(0 if index < 3 else (7 if index == 7 else 8), 1)
    if index >= 5:
        for i in range(2, 7):
            append(i, 16)
    if index == 7:
        append(12, slots)
    lists = 11 if index else 13
    extra = (48 + 56*sync + 48*(sync+1) if index else 24+8*128*slots)
    if index >= 5:
        extra += 16*192
    data.extend([0, rows[2][0]+8, 16 if index >= 5 else 0, 8*lists,
                 1048576 + extra + 24*lists, 0 if index else rows[4][0]])
    return struct.pack(f"<{len(data)}Q", *data)


@cache
def image(target, preset, fork, symbol=LEAF):
    raw, relocs = function_image(target, preset, fork, symbol)
    isa = target.split("-")[1]
    expected = {
        "x86_64": [(3, "slots_room_parts", "rel32")],
        "arm64": [(0, "slots_room_parts", "adrp"), (4, "slots_room_parts", "add_lo12")],
        "riscv64": [(0, "slots_room_parts", "R_RISCV_PCREL_HI20"), (4, ".local+0x0", "R_RISCV_PCREL_LO12_I")],
    }[isa]
    ac.require(relocs[:len(expected)] == expected, f"{target}: incorrect table relocations {relocs}")
    relocs = relocs[len(expected):]
    code = bytearray(raw)
    for off, label, kind in relocs:
        ac.require(target == "linux-riscv64" and label.startswith(".local+"), "nonlocal relocation")
        to = int(label.split("+")[1], 0)
        ac.require(to % 4 == 0 and 0 <= to < len(raw), "invalid transfer")
        if kind == "R_RISCV_BRANCH":
            patch_local(code, off, kind, to)
        else:
            ac.require(kind == "R_RISCV_JAL" and code[off:off+4].hex() == "6f000000", "expected JAL x0")
            d = (to-off) & 0x1fffff
            word = 0x6f | ((d >> 20) << 31) | ((d >> 1) & 1023) << 21 | ((d >> 11) & 1) << 20 | (d & 0xff000)
            code[off:off+4] = word.to_bytes(4, "little")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return bytes(code)


def check_abi(isa, caller, fork, read, site, resume):
    transition = caller == "state_transition"
    # process_slots forwards its slot pointer. state_transition addresses block.slot.
    # Both callers supply adjacent, distinct stack words for extra and epochs.
    setup, reload, skip = {
        "x86_64": (("4889df488b0424488d70084c89f2" if transition else "4889df4c89ea")
                   + "48c744242000000000488d4c24204c8d442428", "488b542428",
                   5 if read(resume+3, 1) == bytes([0x75]) else 9),
        "arm64": (("e00313aa21230091e20317aa" if transition else "e00313aae20316aa")
                  + "ff3300f9e3830191e4a30191", "e13740f9", 4),
        "riscv64": (("268593858b005686" if transition else "26855286")
                    + "02e08a863800", "a265", 4 if read(resume, 1)[0] & 3 == 3 else 2)
    }[isa]
    before = bytes.fromhex(setup)
    ac.require(read(site-len(before), len(before)) == before,
               f"{caller} wrong pointer setup at {site:#x}")
    if transition and FORKS.index(fork) >= 5:
        ac.require(read(resume+skip, len(reload)//2).hex() == reload,
                   f"{caller} wrong epoch reload at {resume:#x}")


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    symbol = LEAF
    suffix = symbol.removeprefix("lantern_")
    os_name, isa = target.split("-")
    reports = []
    objects = cache(archive_object)
    for path, preset, accelerated in profiles(directory, target):
        app = path.name.startswith("lantern-")
        if not app and not all_binaries:
            continue
        raw = path.read_bytes()
        mappings = tuple(executable_mappings(raw, os_name, isa))
        read = mapped_reader(raw, mappings, path)
        constants = mapped_reader(raw, tuple(readonly_mappings(raw, os_name)), path)
        syms = symbol_addresses(path, nm)

        def named(name):
            choices = syms.get(name, ())
            ac.require(len(choices) == 1, f"{path}: expected one {name}")
            return next(iter(choices))

        entries = []
        for prefix in (("", "lx_") if app and isa != "riscv64" else (("lx_" if accelerated else ""),)):
            profile = "lx" if prefix else "scalar"
            blob = bytearray()
            for fork in FORKS:
                stem = (prefix if app else "") + "lantern_" + fork + "_"
                obj = objects(directory, preset, prefix, fork, os_name, isa)
                anchor = named(stem + "process_slots")
                if isa == "riscv64":
                    leaf = max(x for x in syms[symbol] if x < anchor)
                else:
                    leaf = anchor + obj.functions[symbol].offset - obj.functions["lantern_process_slots"].offset
                body = image(target, preset, fork, symbol)
                code = read(leaf, len(body))
                addr = address(isa, read, leaf)
                start = 7 if isa == "x86_64" else 8
                ac.require(code[start:] == body[start:], f"{path}: {stem}{suffix} bytes")
                ac.require(isa == "x86_64" or leaf % 4 == 0, f"{path}: code alignment")
                ac.require(isa != "x86_64" or 0 < leaf < 2**47 - len(code), f"{path}: noncanonical PC")
                table = table_bytes(preset, fork)
                ac.require(addr % 8 == 0 and constants(addr, len(table)) == table,
                           f"{path}: {stem} wrong slot budget table at {addr:#x}")
                bias = 0x80000000 if isa == "riscv64" and leaf < 0x80000000 else 0
                if isa == "riscv64":
                    ac.require(0x80000000 <= leaf+bias <= 0x100000000-len(code), f"{path}: Sail RAM")
                    ac.require(0x80000000 <= addr+bias <= 0x100000000-len(table), f"{path}: table RAM")
                    delta = (addr - leaf) & 0xffffffff
                    hi, lo = struct.unpack_from("<II", code)
                    ac.require(hi >> 12 == ((delta+2048) >> 12) & 0xfffff and lo >> 20 == delta & 4095,
                               f"{path}: noncanonical PC-relative relocation")
                calls = []
                for name in ("process_slots", "state_transition"):
                    fn = obj.functions["lantern_" + name]
                    label = stem + name
                    entry = named(label)
                    caller = read(entry, fn.size)
                    sites = slot.decoded_calls(isa, caller, entry, leaf)
                    ac.require(len(sites) == 1, f"{path}: {label} calls at {sites}")
                    site = entry + sites[0]
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == leaf and (isa != "riscv64" or (site+disp) % 2 == 0),
                               f"{path}: wrong {suffix} target")
                    resume = site + slot.CALL_BYTES[isa]
                    check = resume
                    ac.require(resume <= check < entry + fn.size and check_status(isa, read(check, 6)),
                               f"{path}: unchecked status in {label}")
                    check_abi(isa, name, fork, read, site, resume)
                    calls.append(dict(caller=label, entry=entry, site=site, target=dest, resume=resume, check=check,
                                      displacement=disp, operand=operand.hex(),
                                      caller_sha256=hashlib.sha256(caller).hexdigest()))
                entries.append(dict(name=symbol, fork=fork, profile=profile, address=leaf, bias=bias,
                                    table=addr, table_sha256=hashlib.sha256(table).hexdigest(),
                                    calls=calls, code_bytes=len(body), fetch_bytes=len(code),
                                    body_sha256=hashlib.sha256(code).hexdigest()))
                if bodies and app:
                    blob += struct.pack("<4Q", leaf, addr, len(code), len(table)) + code + table
            if bodies and app:
                stem = suffix.replace("_", "-")
                (directory / f"{stem}-{preset}-{profile}.bin").write_bytes(blob)
        for name in (symbol,):
            if name in syms:
                ac.require({x["address"] for x in entries if x["name"] == name} == syms[name],
                           f"{path}: unbound {name}")
        reports.append(dict(binary=path.name, sha256=hashlib.sha256(raw).hexdigest(), target=target,
                            preset=preset, bindings=entries))
    ac.require(reports, f"no linked products for {target}")
    return reports


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--target", required=True, choices=slot.TARGETS)
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--all-binaries", action="store_true")
    parser.add_argument("--write-bodies", action="store_true")
    args = parser.parse_args()
    for report in check_target(args.directory, args.target, args.nm, args.write_bodies, args.all_binaries):
        print(json.dumps(report, sort_keys=True))
