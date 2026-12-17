#!/usr/bin/env python3
"""Bind the two imported envelope topics from subscription through work dispatch."""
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


ROOT = "lantern_node_envelope_import_event"
CALLERS = ("lantern_node_envelope_done",)


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


def wrapper(isa, topic):
    # The subscribed check precedes encoding. Both the no-subscription and
    # failed-encode branches skip this event's entire work dispatch.
    if isa == "x86_64":
        return (bytes.fromhex("bf") + struct.pack("<I", topic) + bytes.fromhex("48897c2420"),
                bytes.fromhex("4885c0 7433 488d7c2420 498d7578 488d542428"),
                bytes.fromhex("4885c0 751b bf16000000 31f6 31d2 488b4c2428 4531c0 4c8b4c2430"))
    if isa == "arm64":
        return (struct.pack("<2I", 0xd2800000 | topic << 5, 0xf90033e0),
                struct.pack("<4I", 0xb40001a0, 0x910183e0, 0x9101e2c1, 0x9101a3e2),
                struct.pack("<7I", 0xb5000100, 0xd28002c0, 0xd2800001, 0xd2800002,
                            0xf94037e3, 0xd2800004, 0xf9403be5))
    return (struct.pack("<HH", 0x4501 | topic << 2, 0xe02a),
            bytes.fromhex("05c5 0a85 93058a07 3000"),
            bytes.fromhex("19e9 5945 8145 0146 a266 0147 c267"))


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
                ac.require(len(positions) == 2,
                            f"{path}: wrong {caller} sites {positions}")
                for off, topic in zip(sorted(positions), (19, 18)):
                    setup, before, handoff = wrapper(isa, topic)
                    site = start + off
                    resume = site + slot.CALL_BYTES[isa]
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                               f"{path}: wrong transfer to {name}")
                    check = site - len(before) - slot.CALL_BYTES[isa]
                    subscription, _, _ = signed_call(isa, read, check, int(isa == "x86_64"))
                    ac.require(check >= start + len(setup) and subscription == address("lantern_node_api_subscribed")
                               and read(check-len(setup), len(setup)) == setup,
                               f"{path}: wrong subscription or topic {topic}")
                    if sites:
                        ac.require(sites[-1]["work_site"] + slot.CALL_BYTES[isa] == check - len(setup),
                                   f"{path}: event dispatches are not adjacent")
                    action = resume + len(handoff)
                    ac.require(off >= len(before) and text[off-len(before):off] == before and
                               action + slot.CALL_BYTES[isa] <= start + len(text) and
                               read(resume, len(handoff)) == handoff, f"{path}: wrong {caller} event transfer")
                    target_id, _, _ = signed_call(isa, read, action, int(isa == "x86_64"))
                    ac.require(target_id == address("lantern_node_work"), f"{path}: wrong work target")
                    sites.append(dict(caller=caller, entry=start, site=site, resume=resume,
                                      subscription=check, topic=topic, work_site=action, work_entry=target_id,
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
