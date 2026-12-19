#!/usr/bin/env python3
"""Bind the builder insertion leaf and both Gloas callers."""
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

from check_sha256_at_linked import patch_local

COUNT = "lantern_add_builder_to_registry"
CALLERS = ("lantern_gloas_process_builder_deposit_request",
           "lantern_gloas_onboard_builders_from_pending_deposits")

# The first caller stages the slot on its stack. The second stages all
# borrowed fields of the pending deposit after the lookup has finished.
SETUP = {
    "x86_64": (
        ("4889df488d7500488d542428488d4d3c4c8d4550488b433048894424204c8d4c2420", "eb42", "eb42"),
        ("4889df488d742430488d542428488d4c246c4c8d8424800000004c8d8c2488000000", "4885c07560", "4885c07560")),
    "arm64": (
        ("e00313aa81020091e2a3019183f2009184420191691a40f9e93300f9e5830191", "14000014", "14000014"),
        ("e00313aae1c30191e2a30191e3b30291e4030391e5230391", "200300b5", "e00200b5")),
    "riscv64": (
        ("2685ca8530009306c9031307090583b2040316e08a87", "a9a0", "a9a0"),
        ("26850c083000f4009810bc10", "39e9", "31e9")),
}


def linked_body(target, preset, name):
    raw, relocs = function_image(target, preset, "gloas", name)
    code = bytearray(raw)
    for off, label, kind in relocs:
        ac.require(target == "linux-riscv64" and label.startswith(".local+"), "nonlocal relocation")
        to = int(label.split("+")[1], 0)
        ac.require(to % 4 == 0 and 0 <= to < len(raw), "invalid transfer")
        if kind == "R_RISCV_BRANCH":
            patch_local(code, off, kind, to)
        else:
            ac.require(kind == "R_RISCV_JAL" and code[off:off+4].hex() == "6f000000", "expected JAL x0")
            d = (to-off) & 0x1fffff
            word = 0x6f | ((d >> 20) << 31) | ((d >> 1) & 1023) << 21 | ((d >> 11) & 1) << 20 | (d & 0xff000)
            code[off:off+4] = word.to_bytes(4, "little")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return bytes(code)


def transfer(isa, preset, name, start, text, leaf, read):
    setup, mainnet, minimal = SETUP[isa][CALLERS.index(name)]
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
            leaf = named(prefix + "lantern_gloas_add_builder_to_registry")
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
                stem = "add-builder-to-registry"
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
