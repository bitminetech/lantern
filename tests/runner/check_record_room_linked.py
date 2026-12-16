#!/usr/bin/env python3
"""Bind the Phase 0 capacity test and its epoch adapter."""
import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
import check_node_store_slot_linked as slot
from check_get_seed_linked import function_image, profiles, signed_call
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses


ROOT = "lantern_record_room"
CALLERS = ("lantern_phase0_process_epoch", "lantern_phase0_process_participation_record_updates")


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "phase0", name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    branches = [(12, 36, 0x00728063), (32, 8, 0x00000063), (44, 50, 0x0063e063)]
    ac.require(relocs == [(i, f".local+0x{to:x}", "R_RISCV_BRANCH")
                          for i, to, op in branches],
               f"{name}: unexpected local branches")
    data = bytearray(code)
    for i, to, op in branches:
        ac.require(struct.unpack_from("<I", code, i)[0] == op, f"{name}: wrong branch at {i}")
        delta = to - i
        bits = (((delta >> 12) & 1) << 31 | ((delta >> 5) & 63) << 25 |
                ((delta >> 1) & 15) << 8 | ((delta >> 11) & 1) << 7)
        struct.pack_into("<I", data, i, op | bits)
    ac.check_riscv_instruction_boundaries(data)
    return bytes(data)


def wrapper(isa, preset):
    # Current offset, count, previous offset, then the two-word layout.
    main = preset == "mainnet"
    current = 0x290158 if main else 0x1b58
    if isa == "x86_64":
        return struct.pack("<3sI3sI11sI13s", bytes.fromhex("488b8f"), current,
                           bytes.fromhex("488b97"), current+8, bytes.fromhex("4889542420 4889ca 482b97"),
                           current-16, bytes.fromhex("4889542428 4801cf 488d742420"))
    if isa == "arm64":
        loads = (0xd2802b10, 0xf2a00530, 0xf8706809, 0xd2802c10, 0xf2a00530, 0xf870680a,
                 0xd2802910, 0xf2a00530, 0xf870680b) if main else (0xf94dac09, 0xf94db00a, 0xf94da40b)
        return struct.pack(f"<{len(loads)+4}I", *loads, 0x8b090000, 0xcb0b012b, 0xa9062fea, 0x910183e1)
    loads = b""
    for off, reg in ((current, 5), (current+8, 6), (current-16, 7)):
        loads += struct.pack("<I" if main else "<H", 0x002908b7 if main else 0x6889)
        loads += struct.pack("<IHI", ((off & 4095) << 20) | 0x88893, 0x98aa, 0x8b003 | reg << 7)
    return loads + struct.pack("<HI3H", 0x9516, 0x407283b3, 0xe01a, 0xe41e, 0x858a)


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    os_name, isa = target.split("-")
    reports = []
    get_object = cache(archive_object)
    for path, preset, accelerated in profiles(directory, target):
        app = path.name.startswith("lantern-")
        if not app and not all_binaries:
            continue
        raw = path.read_bytes()
        mappings = tuple(executable_mappings(raw, os_name, isa))
        read = mapped_reader(raw, mappings, path)
        syms = symbol_addresses(path, nm)

        def named(name):
            choices = syms.get(name, ())
            ac.require(len(choices) == 1, f"{path}: expected one {name}")
            return next(iter(choices))

        entries = []
        for prefix in (("", "lx_") if app and isa != "riscv64" else ("",)):
            profile = "lx" if prefix or accelerated else "scalar"
            member = "phase0"
            obj = get_object(directory, preset, "", member, os_name, isa)
            name = ROOT
            anchor = CALLERS[0]
            leaf = (named(ROOT) if isa == "riscv64" else
                    named(prefix + anchor) + obj.functions[name].offset - obj.functions[anchor].offset)
            sites = []
            for caller in CALLERS:
                start = named(prefix + caller)
                text = read(start, obj.functions[caller].size)
                positions = slot.decoded_calls(isa, text, start, leaf)
                if caller == CALLERS[1]:
                    ac.require(not positions, f"{path}: the rotation leaf no longer calls {name}")
                    continue
                ac.require(len(positions) == 1, f"{path}: wrong {caller} sites {positions}")
                off = positions[0]
                before = wrapper(isa, preset)
                site = start + off
                resume = site + slot.CALL_BYTES[isa]
                dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                           f"{path}: wrong transfer to {name}")
                ac.require(off >= len(before) and text[off-len(before):off] == before,
                           f"{path}: wrong {caller} setup")
                after = read(resume, 4)
                op = int.from_bytes(after, "little")
                if isa == "x86_64":
                    branch = read(resume+3, 2)
                    ok = after[:3] == bytes.fromhex("4885c0") and (branch[0] == 0x75 or branch == bytes.fromhex("0f85"))
                elif isa == "arm64":
                    ok = op & 0xff00001f == 0xb5000000
                else:
                    ok = (op & 0x01fff07f == 0x51063)
                ac.require(ok, f"{path}: {caller} does not check the status")
                sites.append(dict(caller=caller, entry=start, site=site, resume=resume,
                                  displacement=disp, operand=operand.hex()))
            body = image(target, preset, name)
            ac.require(read(leaf, len(body)) == body, f"{path}: {prefix}{name} bytes differ")
            bias = 0
            if isa == "riscv64":
                bias = 0 if leaf >= 0x80000000 else 0x80000000
                ac.require(leaf % 4 == 0 and 0x80000000 <= leaf + bias <= 0x100000000 - len(body),
                           f"{path}: placement outside Sail RAM")
            if isa == "arm64":
                ac.require(leaf % 4 == 0, f"{path}: unaligned code")
            if isa == "x86_64":
                ac.require(0 < leaf < 2**47 - len(body), f"{path}: noncanonical entry")
            if bodies and app:
                stem = name.removeprefix("lantern_").replace("_", "-")
                (directory / f"{stem}-{preset}-{profile}.bin").write_bytes(body)
            entries.append(dict(name=name, profile=profile, address=leaf, bias=bias, calls=sites, member=member,
                                body_sha256=hashlib.sha256(body).hexdigest()))
        for name in (ROOT,):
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
