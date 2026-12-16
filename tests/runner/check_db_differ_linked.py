#!/usr/bin/env python3
"""Bind the database word comparison and all three state diff adapters."""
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


ROOT = "lantern_db_differ"
CALLERS = ("lantern_db_state_diff",)


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    branches = [(20, 48, 0x01c2e063), (44, 92, 0x63), (60, 76, 0x0053f063),
                (84, 92, 0x0063f063), (88, 52, 0x01c3e063)]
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


def wrapper(isa):
    # The range starts with two loop-invariant lengths. Each of the three
    # sites spills the current word index and reads the separate u64 flag.
    if isa == "x86_64":
        return (bytes.fromhex("490f47ed 48896c2450 4c896c2458"),
                bytes.fromhex("48897c2460 4889df 4c89e6 488d542450 488d4a18"), bytes.fromhex("48837c246800"))
    if isa == "arm64":
        return (struct.pack("<2I", 0x9a963294, 0xa9095bf4),
                struct.pack("<5I", 0xf90053fa, 0xaa1303e0, 0xaa1503e1, 0x910243e2, 0x91006043),
                struct.pack("<I", 0xf94057e0))
    return (struct.pack("<3H", 0x8952, 0xf84a, 0xfc52),
            struct.pack("<4HI", 0xe0e2, 0x8526, 0x85ce, 0x1810, 0x01860693), struct.pack("<H", 0x6526))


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
            member = "common"
            obj = get_object(directory, preset, "", member, os_name, isa)
            name = ROOT
            anchor = CALLERS[0]

            def address(symbol):
                if isa == "riscv64":
                    return named(symbol)
                return named(prefix + anchor) + obj.functions[symbol].offset - obj.functions[anchor].offset

            leaf = address(name)
            sites = []
            for caller, count in zip(CALLERS, (3,)):
                start = address(caller)
                text = read(start, obj.functions[caller].size)
                positions = slot.decoded_calls(isa, text, start, leaf)
                ac.require(len(positions) == count, f"{path}: wrong {caller} sites {positions}")
                init, before, after = wrapper(isa)
                ac.require(text[:min(positions)].count(init) == 1, f"{path}: wrong range initialization")
                for off in positions:
                    site = start + off
                    resume = site + slot.CALL_BYTES[isa]
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                               f"{path}: wrong transfer to {name}")
                    ac.require(off >= len(before) and text[off-len(before):off] == before and
                               read(resume, len(after)) == after, f"{path}: wrong {caller} setup or reload")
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
