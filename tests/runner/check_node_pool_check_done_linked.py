#!/usr/bin/env python3
"""Bind the pool completion decision and conditional drop."""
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


ROOT = "lantern_node_pool_check_done"
CALLERS = ("lantern_node_event",)


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


def wrapper(isa):
    from check_node_pool_drop_linked import wrapper as drop_wrapper
    setup, _ = drop_wrapper(isa, "lantern_node_event")

    # Bound the index before forming the slot address. Drop only on success
    # with a nonzero flag, using the very same selected slot.
    if isa == "x86_64":
        return (bytes.fromhex("498b4c2438 4c8b93580e0000 488b83500e0000 4801d8 4c39d1 735b "
                              "486bc960 4c8d2c08 4c89e7 4c89ee 488d542450"),
                bytes.fromhex("4885c0 753e 48837c245000 7436") + setup)
    if isa == "arm64":
        return (struct.pack("<11I", 0xf9401ea9, 0xf9472a6a, 0xf9472e6b, 0x8b0a026a,
                            0xeb0b013f, 0x540002a2, 0xd2800c0c, 0x9b0c2936,
                            0xaa1503e0, 0xaa1603e1, 0x910243e2),
                struct.pack("<3I", 0xb50001c0, 0xf9404be9, 0xb4000189) + setup)
    return (bytes.fromhex("83b38903 8568 938888e5 a698 03b30800 8568 938808e5 a698 83b20800 "
                          "a692 63fe6304 13030006 b3836302 338a7200 4e85 d285 1018"),
            bytes.fromhex("1ded c272 638d0202") + setup)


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
                    before, handoff = wrapper(isa)
                    site = start + off
                    resume = site + slot.CALL_BYTES[isa]
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                               f"{path}: wrong transfer to {name}")
                    action = resume + len(handoff)
                    ac.require(off >= len(before) and text[off-len(before):off] == before and
                               action + slot.CALL_BYTES[isa] <= start + len(text) and
                               read(resume, len(handoff)) == handoff, f"{path}: wrong {caller} drop transfer")
                    drop, _, _ = signed_call(isa, read, action, int(isa == "x86_64"))
                    ac.require(drop == address("lantern_node_pool_drop"), f"{path}: wrong drop target")
                    sites.append(dict(caller=caller, entry=start, site=site, resume=resume,
                                      drop_site=action, drop_entry=drop,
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
