#!/usr/bin/env python3
"""Bind the produceBlockV3 failure decision and both HTTP handoffs."""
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


ROOT = "lantern_node_produce_fail_at"
CALLERS = ("lantern_node_engine_failed", "lantern_node_event")


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


def wrapper(isa, caller):
    # Check the target load, Node_api bounds test, 720-byte stride, and
    # transfer of the same entry and nonzero HTTP code after success.
    event = caller == "lantern_node_event"
    if isa == "x86_64":
        index = "498b7c2438" if event else "488bbb88010000"
        return (bytes.fromhex(index + " 488b83100e0000 488b8b080e0000 4801d9 4839c7 732e "
                              "4c69efd0020000 4901cd 4c89ef 488d742420"),
                bytes.fromhex("4885c0 7512 488b742420 4885f6 7408 4c89ef"))
    if isa == "arm64":
        index = 0xf9401ea0 if event else 0xf940c660
        return (struct.pack("<10I", index, 0xf9470669, 0xf9470a6a, 0x8b090269, 0xeb0a001f,
                            0x54000162, 0xd2805a0a, 0x9b0a2416, 0xaa1603e0, 0x910183e1),
                struct.pack("<4I", 0xb50000a0, 0xf94033e1, 0xb4000061, 0xaa1603e0))
    index = "03b58903" if event else "03b58418"
    return (bytes.fromhex(index + " 8568 938808e1 a698 03b30800 8568 938888e0 a698 83b20800 "
                          "a692 63756502 1303002d 330a6502 169a 5285 8a85"),
            bytes.fromhex("01e9 8265 91c5 5285"))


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
                for off in sorted(positions):
                    before, handoff = wrapper(isa, caller)
                    site = start + off
                    resume = site + slot.CALL_BYTES[isa]
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                               f"{path}: wrong transfer to {name}")
                    action = resume + len(handoff)
                    ac.require(off >= len(before) and text[off-len(before):off] == before and
                               action + slot.CALL_BYTES[isa] <= start + len(text) and
                               read(resume, len(handoff)) == handoff, f"{path}: wrong {caller} HTTP code transfer")
                    target_id, _, _ = signed_call(isa, read, action, int(isa == "x86_64"))
                    ac.require(target_id == address("lantern_node_produce_fail"), f"{path}: wrong failure target")
                    sites.append(dict(caller=caller, entry=start, site=site, resume=resume,
                                      failure_site=action, failure_entry=target_id,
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
