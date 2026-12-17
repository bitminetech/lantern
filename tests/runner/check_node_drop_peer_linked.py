#!/usr/bin/env python3
"""Bind peer removal, including the stream cleanup loop at the caller."""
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


ROOT = "lantern_node_drop_peer"
CALLERS = ("lantern_node_notice",)


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


def wrapper(isa):
    # Compare each stream's peer handle, call end_stream on a match and
    # restart after compaction. Only the empty tail reaches the removal.
    if isa == "x86_64":
        return (bytes.fromhex("4889d7 4989fc 4d8b2c24 488b8b90000000 488bbb88000000 4801df "
                              "488b93a8000000 4885c9 7415 4c3b6f08 7507"),
                bytes.fromhex("ebd6 4801d7 48ffc9 ebe6 4c89e7 488b5378 4801da 4829d7 "
                              "48897c2420 488d7c2420 488db380000000"))
    if isa == "arm64":
        return (struct.pack("<12I", 0xaa0103e0, 0xaa0003f5, 0xf94002b6, 0xf9404669,
                            0xf9404a6a, 0x8b090269, 0xf940566b, 0xb400014a, 0xf940052c,
                            0xeb16019f, 0x54000081, 0xaa0903e0),
                struct.pack("<11I", 0x17fffff6, 0x8b0b0129, 0xd100054a, 0x17fffff7,
                            0xaa1503e0, 0xf9403e62, 0x8b020262, 0xcb020000, 0xf90033e0,
                            0x910183e0, 0x91020261))
    return (bytes.fromhex("2e85 aa89 03ba0900 03b30409 c864 2695 83b3840a 630e0300 033e8500 63174e01"),
            bytes.fromhex("c5b7 1e95 7d13 ddb7 4e85 b07c 2696 118d 2ae0 0a85 93850408"))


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
            anchor = slot.ANCHOR

            def address(symbol):
                if isa == "riscv64":
                    return named(symbol)
                return named(prefix + anchor) + obj.functions[symbol].offset - obj.functions[anchor].offset

            leaf = address(name)
            sites = []
            for caller in CALLERS:
                start = address(caller)
                text = read(start, obj.functions[caller].size)
                positions = slot.decoded_calls(isa, text, start, leaf)
                ac.require(len(positions) == 1,
                            f"{path}: wrong {caller} sites {positions}")
                for off in positions:
                    scan, before = wrapper(isa)
                    site = start + off
                    resume = site + slot.CALL_BYTES[isa]
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                               f"{path}: wrong transfer to {name}")
                    ac.require(off >= len(before) and text[off-len(before):off] == before,
                               f"{path}: wrong {caller} offset or part arguments")
                    close = site - len(before) - slot.CALL_BYTES[isa]
                    ac.require(close - len(scan) >= start and read(close - len(scan), len(scan)) == scan,
                               f"{path}: wrong stream cleanup loop")
                    target_pc, _, _ = signed_call(isa, read, close, int(isa == "x86_64"))
                    ac.require(target_pc == address("lantern_node_end_stream"), f"{path}: wrong cleanup")
                    sites.append(dict(caller=caller, entry=start, site=site, resume=resume,
                                      cleanup=close, displacement=disp, operand=operand.hex()))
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
