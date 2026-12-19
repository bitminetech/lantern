#!/usr/bin/env python3
"""Bind the builder sweep withdrawal leaf and the Gloas expected-withdrawals caller."""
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

COUNT = "lantern_get_builders_sweep_withdrawals"
CALLERS = ("lantern_gloas_get_expected_withdrawals",)

# Pin the scratch header write, all five arguments and the failure branch.
SETUP = {
    "x86_64": ("488945004889df4c89fe498d5424104889e94d89f0", "4885c00f8581000000"),
    "arm64": ("890200f9e00313aae10318aaa2420091e30314aae40317aa", "c00600b5"),
    "riscv64": ("233059002685da8513860901ca865687", "7ded"),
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


def transfer(isa, name, start, text, leaf, read):
    setup, restore = SETUP[isa]
    before = bytes.fromhex(setup)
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
            leaf = named(prefix + "lantern_gloas_get_builders_sweep_withdrawals")
            sites = []
            for caller in CALLERS:
                at = named(prefix + caller)
                text = read(at, obj.functions[caller].size)
                sites.append(transfer(isa, caller, at, text, leaf, read))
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
                stem = "get-builders-sweep-withdrawals"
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
