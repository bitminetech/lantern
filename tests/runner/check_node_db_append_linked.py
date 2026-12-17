#!/usr/bin/env python3
"""Bind the DB_APPEND writer to linked callers and both core profiles."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
import check_node_store_slot_linked as slot
from check_get_seed_linked import function_image, profiles, signed_call
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses

APPEND = "lantern_node_db_append"
BACKFILL = "lantern_node_backfill_link"
PUT = "lantern_node_db_put"
SIDECARS = "lantern_node_db_sidecars"
CALLS = {name: (APPEND,) for name in (BACKFILL, PUT, SIDECARS)}


def image(target, preset, name):
    code, relocs = function_image(target, preset, None, name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


def wrapper(raw, name, isa):
    shape = {"arm64": slot.arm_wrapper, "x86_64": slot.x86_wrapper, "riscv64": slot.rv_wrapper}[isa]
    prologue, frame, _, _, _ = shape(raw, name)
    # Backfill reuses the last part of its 112 local bytes for a fork
    # lookup after the append loop. Recover the original frame boundary.
    if name == "lantern_node_backfill_link":
        frame += slot.NODE_FORK_LOCALS[isa]
    ac.require(frame == {"x86_64": 96, "arm64": 160, "riscv64": 64}[isa],
               f"{name}: unexpected caller frame {frame}")
    local = {"x86_64": 32, "arm64": 96, "riscv64": 0}[isa]
    # Save the sidecar flag, pass the actions pointer, then form the BufferId
    # and segment addresses. The final three arguments point into the frame.
    if isa == "x86_64":
        before = bytes.fromhex({
            BACKFILL: "48c784248800000000000000 4c89ff 498d742448 488d942480000000",
            PUT: "48c784248800000000000000 4c89ff 488d742478 488d93e8010000",
            SIDECARS: "48c784249000000001000000 4c89ff 488b442478 488d7030 488d942488000000",
        }[name])
        before += slot.x86_stack(0x8d, 1, local + (112 if name == SIDECARS else 104))
        before += bytes.fromhex("4c8d442470 4c8d4c2420")
    elif isa == "arm64":
        setup = {
            BACKFILL: (0xf90067ff, 0xaa1803e0, 0x91012341, 0x910303e2, 0x910323e3),
            PUT: (0xf90067ff, 0xaa1803e0, 0x9102e3e1, 0x9107a262, 0x910323e3),
            SIDECARS: (0xd2800029, 0xf9006be9, 0xaa1803e0, 0xf9405fec, 0x9100c181, 0x910323e2, 0x910343e3),
        }[name]
        before = b"".join(slot.u32(word) for word in (*setup, 0x9102c3e4, 0x910183e5))
    else:
        before = bytes.fromhex({
            BACKFILL: "82f4 5a85 93858904 9010 b410",
            PUT: "82f4 5a85 ac08 1386841e b410",
            SIDECARS: "8542 96f8 5a85 e662 93850203 b010 9418",
        }[name]) + bytes.fromhex("9808 8a87")
    return prologue, local, before


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    os_name, isa = target.split("-")
    reports = []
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
            obj = archive_object(directory, preset, prefix, "common", os_name, isa)
            anchor = prefix + slot.ANCHOR
            base = named(anchor) - obj.text_labels[anchor]

            def entry(name):
                if isa == "riscv64":
                    return named(name)
                return base + obj.functions[name].offset

            leaves = {name: entry(name) for name in (APPEND,)}
            verified = {name: [] for name in leaves}
            for caller, expected in CALLS.items():
                symbol = obj.functions[caller]
                start = entry(caller)
                text = read(start, symbol.size)
                sites = []
                for name, leaf in leaves.items():
                    frame, record, before = wrapper(ac.chunk(obj.text, symbol.offset, symbol.size), caller, isa)
                    ac.require(text.startswith(frame), f"{path}: {caller} frame changed")
                    setup = slot.locate(text, before, 1) if name in expected else []
                    actual = slot.decoded_calls(isa, text, start, leaf)
                    ac.require(actual == setup, f"{path}: {caller} transfers {actual} to {name}, setups {setup}")
                    sites.extend((off, name) for off in setup)
                sites.sort()
                ac.require(tuple(fn for _, fn in sites) == expected, f"{path}: {caller} sites {sites}")
                for off, name in sites:
                    site = start + off
                    resume = site + slot.CALL_BYTES[isa]
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == leaves[name],
                               f"{path}: {caller} wrong destination")
                    ac.require(isa != "riscv64" or (site + disp) % 2 == 0, "odd JALR address")
                    verified[name].append(dict(caller=caller, entry=start, site=site, resume=resume,
                                               displacement=disp, operand=operand.hex(), record_offset=record))
            profile = "lx" if prefix or accelerated else "scalar"
            for name, leaf in leaves.items():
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
                entries.append(dict(name=name, profile=profile, address=leaf, bias=bias, calls=verified[name],
                                    body_sha256=hashlib.sha256(body).hexdigest()))
        for name in (APPEND,):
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
