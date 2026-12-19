#!/usr/bin/env python3
"""Bind the pending deposit counter and the Gloas upgrade call."""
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

COUNT = "lantern_upgrade_builder_count"
CALLERS = ("lantern_gloas_upgrade_size", "lantern_gloas_upgrade_to_gloas")

# Load the Fulu pending_deposits PartRef at the preset-specific offset.
# Pass its table and descriptor, and use the existing frame for the count.
SETUP = {
    "x86_64": ("488db3b8c22900", "488db3b8280000", "488b3e4801df488d542408", ""),
    "arm64": ("015798d22105a0f2", "011785d2", "6102018b200040f96002008be2830191", "fa3340f9"),
    "riscv64": ("b7c529009385852b", "8d659385858b", "a695886126950a86", "026c"),
}


def linked_body(target, preset, name):
    body, relocs = function_image(target, preset, "gloas", name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return body
    branches = [(12, 24, "63e06200"), (36, 44, "63100300"), (52, 8, "63900200")]
    ac.require(relocs == [(i, f".local+0x{to:x}", "R_RISCV_BRANCH") for i, to, _ in branches],
               f"{name}: unexpected local branch targets")
    code = bytearray(body)
    for i, to, op in branches:
        ac.require(code[i:i + 4] == bytes.fromhex(op), f"{name}: wrong comparison")
        delta = to - i
        ac.require(-4096 <= delta < 4096 and delta % 2 == 0, f"{name}: invalid branch span")
        immediate = (((delta >> 12) & 1) << 31 | ((delta >> 5) & 63) << 25 |
                     ((delta >> 1) & 15) << 8 | ((delta >> 11) & 1) << 7)
        word = int.from_bytes(code[i:i + 4], "little") | immediate
        code[i:i + 4] = word.to_bytes(4, "little")
    ac.check_riscv_instruction_boundaries(code)
    return bytes(code)


def transfer(isa, preset, name, start, text, leaf, read):
    mainnet, minimal, tail, restore = SETUP[isa]
    before = bytes.fromhex((mainnet if preset == "mainnet" else minimal) + tail)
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
        ac.require(read(resume, len(after)) == after, f"{name}: incorrect count reload")
    return dict(caller=name, entry=start, site=site, resume=resume,
                displacement=disp, operand=operand.hex())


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
            # Checked sizing now accumulates bytes directly, without a call.
            sizing = read(start, obj.functions[CALLERS[0]].size)
            ac.require(not slot.decoded_calls(isa, sizing, start, leaf), f"{path}: unexpected sizing call")
            for caller in CALLERS[1:]:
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
                stem = "upgrade-builder-count"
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
