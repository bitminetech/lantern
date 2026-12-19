#!/usr/bin/env python3
"""Check each state copy sizing body, read-only table and call at its linked address."""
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

LEAF = "lantern_beacon_state_copy_size"
FORKS = tuple(ac.FORKS)


def descriptor(preset, fork):
    minimal = preset == "minimal"
    phase, sync, fulu = (7144, 10328, 10600) if minimal else (2687464, 2736728, 2737384)
    first = 4280 if minimal else 524472
    end = (phase, sync, sync+16, sync+48, sync+48, sync+144, fulu, 14664 if minimal else 3135296)
    index = FORKS.index(fork)
    rows = []

    def flat(field, stride, room):
        rows.append((field, stride, room, stride, 0))

    flat(first, 32, 48)
    flat(first+88, 72, 8)
    flat(first+112, 128, 0)
    flat(first+128, 8, 0)
    if index == 0:
        rows += [(phase-160, 0, 56, 424, 0), (phase-144, 0, 56, 424, 0)]
    else:
        flat(phase-160, 1, 0)
        flat(phase-144, 1, 0)
        flat(phase, 8, 0)
    if 2 <= index < 7:
        rows.append((sync, 0, 0, 0, 592 if index == 2 else 624 if index == 3 else 640))
    if index >= 3:
        flat(sync+(48 if index == 7 else 32), 64, 16)
    if index >= 5:
        start = sync+(112 if index == 7 else 96)
        flat(start, 192, 24)
        flat(start+16, 24, 32)
        flat(start+32, 16, 40)
    if index == 7:
        builders = fulu+16
        pending = builders + 24 + (8 if minimal else 1024) + 112*(8 if minimal else 32)
        flat(builders, 96, 64)
        flat(pending, 40, 72)
        rows.append((pending+16, 0, 0, 0, 248 + 48*4096))
        rows.append((pending+32, 48, 0, 0, 48*(4 if minimal else 16)))
    return end[index], [(*row, (2**64-1)//max(1, row[3])) for row in rows]


def table_bytes(preset, fork):
    fixed, rows = descriptor(preset, fork)
    return struct.pack("<Q", fixed) + b"".join(struct.pack("<6Q", *row) for row in rows) + bytes(8)


def address(isa, read, pc):
    if isa == "x86_64":
        ac.require(read(pc, 3).hex() == "488d0d", "expected LEA rcx")
        return pc + 7 + struct.unpack("<i", read(pc+3, 4))[0]
    hi, lo = struct.unpack("<II", read(pc, 8))
    if isa == "riscv64":
        ac.require(hi & 0xfff == 0x697 and lo & 0xfffff == 0x68693, "expected AUIPC/ADDI a3")
        return pc + sign_extend(hi & 0xfffff000, 32) + sign_extend(lo >> 20, 12)
    ac.require(hi & 0x9f00001f == 0x90000003 and lo & 0xffc003ff == 0x91000063,
               "expected ADRP/ADD x3")
    pages = sign_extend(((hi >> 5 & 0x7ffff) << 2) | (hi >> 29 & 3), 21)
    return (pc & ~4095) + pages*4096 + (lo >> 10 & 4095)


@cache
def image(target, preset, fork, symbol=LEAF):
    raw, relocs = function_image(target, preset, fork, symbol)
    isa = target.split("-")[1]
    expected = {
        "x86_64": [(3, "state_copy_parts", "rel32")],
        "arm64": [(0, "state_copy_parts", "adrp"), (4, "state_copy_parts", "add_lo12")],
        "riscv64": [(0, "state_copy_parts", "R_RISCV_PCREL_HI20"), (4, ".local+0x0", "R_RISCV_PCREL_LO12_I")],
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


def after_dispatch(isa, read, pc):
    # Fork arms other than Gloas jump to the shared status check.
    raw = read(pc, 5)
    op = int.from_bytes(raw[:4], "little")
    if isa == "x86_64":
        if raw[0] == 0xeb:
            return pc + 2 + sign_extend(raw[1], 8)
        if raw[0] == 0xe9:
            return pc + 5 + int.from_bytes(raw[1:], "little", signed=True)
    if isa == "arm64" and op >> 26 == 5:
        return pc + 4 * sign_extend(op & 0x3ffffff, 26)
    if isa == "riscv64" and op & 0xe003 == 0xa001:
        # C.J displacement bits, low to high.
        bits = (3, 4, 5, 11, 2, 7, 6, 9, 10, 8, 12)
        return pc + sign_extend(sum(((op >> b) & 1) << i for i, b in enumerate(bits, 1)), 12)
    return pc


def check_status(isa, data):
    if isa == "x86_64":
        return data.startswith((bytes.fromhex("4885c075"), bytes.fromhex("4885c00f85")))
    op = int.from_bytes(data[:4], "little")
    if isa == "arm64":
        return op & 0xff00001f == 0xb5000000
    return op & 0x1fff07f == 0x51063 or op & 0xe383 == 0xe101


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False, *, copying=False):
    symbol = "lantern_beacon_state_copy" if copying else LEAF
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
                leaf = named(stem + suffix)
                body = image(target, preset, fork, symbol)
                code = read(leaf, len(body))
                addr = address(isa, read, leaf)
                start = 7 if isa == "x86_64" else 8
                ac.require(code[start:] == body[start:], f"{path}: {stem}{suffix} bytes")
                ac.require(isa == "x86_64" or leaf % 4 == 0, f"{path}: code alignment")
                ac.require(isa != "x86_64" or 0 < leaf < 2**47 - len(code), f"{path}: noncanonical PC")
                table = table_bytes(preset, fork)
                ac.require(addr % 8 == 0 and constants(addr, len(table)) == table,
                           f"{path}: {stem} wrong StateRoom descriptor at {addr:#x}")
                bias = 0x80000000 if isa == "riscv64" and leaf < 0x80000000 else 0
                if isa == "riscv64":
                    ac.require(0x80000000 <= leaf+bias <= 0x100000000-len(code), f"{path}: Sail RAM")
                    ac.require(0x80000000 <= addr+bias <= 0x100000000-len(table), f"{path}: table RAM")
                    delta = (addr - leaf) & 0xffffffff
                    hi, lo = struct.unpack_from("<II", code)
                    ac.require(hi >> 12 == ((delta+2048) >> 12) & 0xfffff and lo >> 20 == delta & 4095,
                               f"{path}: noncanonical PC-relative relocation")
                calls = []
                if not copying:
                    copier = named(stem + "beacon_state_copy")
                    copier_bytes = read(copier, obj.functions["lantern_beacon_state_copy"].size)
                    ac.require(not slot.decoded_calls(isa, copier_bytes, copier, leaf),
                               f"{path}: unexpected call to sizing in inline copy")
                callers = ("node_anchor", "node_archive_state", "node_anchor_block")
                for name in callers + (("app_regrow",) if app else ()):
                    if name == "app_regrow":
                        app_obj = objects(directory, preset, prefix, "app", os_name, isa)
                        fn = app_obj.functions["lantern_app_regrow"]
                        label = "lantern_app_regrow"
                        anchor = prefix + "lantern_app_main"
                        entry = named(label) if isa == "riscv64" else named(anchor) + fn.offset - app_obj.text_labels[anchor]
                    else:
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
                    check = after_dispatch(isa, read, resume) if name == "app_regrow" else resume
                    ac.require(resume <= check < entry + fn.size and check_status(isa, read(check, 6)),
                               f"{path}: unchecked status in {label}")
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
