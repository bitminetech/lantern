#!/usr/bin/env python3
"""Bind the self-build bid leaf and its Gloas upgrade call."""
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

COUNT = "lantern_upgrade_bid"
CALLERS = ("lantern_gloas_upgrade_to_gloas",)

# Form the destination from out and the part cursor, advance the cursor,
# then pass pre, scratch and bid. Pin the branch on the status as well.
SETUP = {
    "x86_64": ("4b8d3c3e4901cf4889fa4889df4c89ee", "4885c00f85e600000031c0", "4885c00f85e400000031c0"),
    "arm64": ("e002188b1803098be20300aa e00313aa e10316aa", "000900b50a0080d2", "800700b50a0080d2"),
    "riscv64": ("33856a011a9b2a862685d285", "631705108142", "6ded8142"),
}


def linked_body(target, preset, name):
    body, relocs = function_image(target, preset, "gloas", name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(body)
    return body


def transfer(isa, preset, name, start, text, leaf, read):
    setup, mainnet, minimal = SETUP[isa]
    before = bytes.fromhex(setup)
    restore = mainnet if preset == "mainnet" else minimal
    positions = slot.decoded_calls(isa, text, start, leaf)
    ac.require(len(positions) == 1, f"{name}: expected one direct call")
    off, = positions
    ac.require(off >= len(before) and text[off - len(before):off] == before,
               f"{name}: incorrect input address sequence")
    site = start + off
    resume = site + slot.CALL_BYTES[isa]
    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
    ac.require(dest == leaf and resume + 4 <= start + len(text), f"{name}: incorrect transfer")
    if isa == "riscv64":
        ac.require((site + disp) % 2 == 0, "odd JALR address")
    if restore:
        after = bytes.fromhex(restore)
        ac.require(read(resume, len(after)) == after, f"{name}: incorrect return branch")
    return dict(caller=name, entry=start, site=site, resume=resume,
                displacement=disp, operand=operand.hex(), target=dest,
                caller_sha256=hashlib.sha256(text).hexdigest())


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    os_name, isa = target.split("-")
    reports = []
    for path, preset, accelerated in profiles(directory, target):
        app = path.name.startswith("lantern-")
        if not app and (not all_binaries or "-gloas" not in path.name):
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
            obj = archive_object(directory, preset, "", "gloas", os_name, isa)
            start = named(prefix + CALLERS[0])
            leaf = (named(COUNT) if isa == "riscv64" else
                    start + obj.functions[COUNT].offset - obj.functions[CALLERS[0]].offset)
            sites = []
            for caller in CALLERS:
                at = named(prefix + caller)
                text = read(at, obj.functions[caller].size)
                sites.append(transfer(isa, preset, caller, at, text, leaf, read))
            name = COUNT
            profile = "lx" if prefix or accelerated else "scalar"
            body = linked_body(target, preset, name)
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
                stem = "upgrade-bid"
                (directory / f"{stem}-{preset}-{profile}.bin").write_bytes(body)
            entries.append(dict(name=name, profile=profile, address=leaf, bias=bias, calls=sites,
                                body_sha256=hashlib.sha256(body).hexdigest()))
        if COUNT in syms:
            ac.require({x["address"] for x in entries} == syms[COUNT], f"{path}: unbound {COUNT}")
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
