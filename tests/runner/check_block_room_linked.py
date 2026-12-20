#!/usr/bin/env python3
"""Bind the block capacity table, code and status-checked callers."""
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

LEAF = "lantern_block_room"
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
    f = FORKS.index(fork)
    data = [rows[1][0], rows[2][0]]
    if f < 6:
        data.extend(row[0] for row in rows[3:6])
        data.extend([rows[6][0] if f else 0, rows[7][0] if f >= 2 else 0])
    else:
        data.extend([0] * 5)
    if f >= 5:
        data.append(496 if preset == "mainnet" else 440)
        start = 8 if f == 7 else 9
        data.extend(row[0] for row in rows[start:start+3])
    else:
        data.extend([0] * 4)
    if f == 7:
        data.extend(row[0] for row in rows[11:15])
        data.extend([464, 48*16] if preset == "mainnet" else [408, 48*4])
    else:
        data.extend([0] * 6)
    return struct.pack("<17Q", *data)


@cache
def image(target, preset, fork, symbol=LEAF):
    raw, relocs = function_image(target, preset, fork, symbol)
    isa = target.split("-")[1]
    expected = {
        "x86_64": [(3, "block_room_parts", "rel32")],
        "arm64": [(0, "block_room_parts", "adrp"), (4, "block_room_parts", "add_lo12")],
        "riscv64": [(0, "block_room_parts", "R_RISCV_PCREL_HI20"), (4, ".local+0x0", "R_RISCV_PCREL_LO12_I")],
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
    # Load the body offset at 88 from the block, add the block base and
    # supply the saved state and the computed body pointer in ABI order.
    setup = {
        "x86_64": ("488b45604c8b7d584901ef4889df4c89fe", "488b4860488b70584801c64889df"),
        "arm64": ("893240f99902198be00313aae10319aa", "293340f92103018be00313aa"),
        "riscv64": ("83320906833b8905ca9b2685de85", "83b20b0683b58b05de952685"),
    }[isa][caller == "state_transition"]
    n = len(setup)//2
    ac.require(read(site-n, n).hex() == setup, f"{caller} wrong block input setup at {site:#x}")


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
                anchor = named(stem + "process_block")
                if isa == "riscv64":
                    leaf = max(x for x in syms[symbol] if x < anchor)
                else:
                    leaf = anchor + obj.functions[symbol].offset - obj.functions["lantern_process_block"].offset
                body = image(target, preset, fork, symbol)
                code = read(leaf, len(body))
                addr = address(isa, read, leaf)
                start = 7 if isa == "x86_64" else 8
                ac.require(code[start:] == body[start:], f"{path}: {stem}{suffix} bytes")
                ac.require(isa == "x86_64" or leaf % 4 == 0, f"{path}: code alignment")
                ac.require(isa != "x86_64" or 0 < leaf < 2**47 - len(code), f"{path}: noncanonical PC")
                table = table_bytes(preset, fork)
                ac.require(addr % 8 == 0 and constants(addr, len(table)) == table,
                           f"{path}: {stem} wrong block budget table at {addr:#x}")
                bias = 0x80000000 if isa == "riscv64" and leaf < 0x80000000 else 0
                if isa == "riscv64":
                    ac.require(0x80000000 <= leaf+bias <= 0x100000000-len(code), f"{path}: Sail RAM")
                    ac.require(0x80000000 <= addr+bias <= 0x100000000-len(table), f"{path}: table RAM")
                    delta = (addr - leaf) & 0xffffffff
                    hi, lo = struct.unpack_from("<II", code)
                    ac.require(hi >> 12 == ((delta+2048) >> 12) & 0xfffff and lo >> 20 == delta & 4095,
                               f"{path}: noncanonical PC-relative relocation")
                calls = []
                for name in ("process_block", "state_transition"):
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
