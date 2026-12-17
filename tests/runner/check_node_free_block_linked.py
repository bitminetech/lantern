#!/usr/bin/env python3
"""Bind the block prefix release and both ordered backfill handoffs."""
import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_node_free_envelope_linked import wrapper as envelope_setup
import check_node_store_slot_linked as slot
from check_get_seed_linked import function_image, profiles, signed_call
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses


ROOT = "lantern_node_free_block"
CALLERS = ("lantern_node_backfill_link",)


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


def wrapper(isa, caller, index):
    # Both loops use the same stack word once the DB record is dead.
    # Check status and ID before transferring BYTES_FREE with a zero argument.
    backfill = caller == "lantern_node_backfill_link"
    if isa == "x86_64":
        arg = "4c89e7"
        return (bytes.fromhex(arg + " 488d742420"),
                bytes.fromhex("4885c0 7516 488b742420 4885f6 740c bf04000000 31d2"))
    if isa == "arm64":
        reg = (26, 21)[index] if backfill else 0
        arg = 0xaa0003e0 | (reg << 16)
        return (struct.pack("<II", arg, 0x910183e1),
                struct.pack("<5I", 0xb50000c0, 0xf94033e1, 0xb4000081, 0xd2800080, 0xd2800002))
    arg = "4e85"
    return (bytes.fromhex(arg + " 8a85"), bytes.fromhex("09e9 8265 99c5 1145 0146"))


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
                ac.require(len(positions) == (2 if caller == "lantern_node_backfill_link" else 1),
                            f"{path}: wrong {caller} sites {positions}")
                for index, off in enumerate(sorted(positions)):
                    before, handoff = wrapper(isa, caller, index)
                    site = start + off
                    resume = site + slot.CALL_BYTES[isa]
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                               f"{path}: wrong transfer to {name}")
                    action = resume + len(handoff)
                    ac.require(off >= len(before) and text[off-len(before):off] == before and
                               action + slot.CALL_BYTES[isa] <= start + len(text) and
                               read(resume, len(handoff)) == handoff, f"{path}: wrong {caller} ID transfer")
                    target_id, _, _ = signed_call(isa, read, action, int(isa == "x86_64"))
                    ac.require(target_id == address("lantern_node_ids"), f"{path}: wrong release target")
                    setup, _ = envelope_setup(isa, caller, index)
                    follow = action + slot.CALL_BYTES[isa]
                    envelope, _, _ = signed_call(isa, read, follow + len(setup), int(isa == "x86_64"))
                    ac.require(read(follow, len(setup)) == setup and
                               envelope == address("lantern_node_free_envelope"),
                               f"{path}: wrong second release")
                    sites.append(dict(caller=caller, entry=start, site=site, resume=resume,
                                      release_site=action, release_entry=target_id,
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
