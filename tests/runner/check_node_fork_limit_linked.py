#!/usr/bin/env python3
"""Bind stream request limits to linked callers and both core profiles."""
import argparse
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

BLOCKS = "lantern_node_max_blocks"
BLOBS = "lantern_node_max_blobs"
CALLS = {
    "lantern_node_request": (BLOCKS, BLOBS, BLOCKS, BLOBS, BLOCKS),
}


def image(target, preset, name):
    code, relocs = function_image(target, preset, None, name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    cap = 36 if name == BLOBS else 32
    ac.require(relocs == [(off, f".local+0x{off + 8:x}", "R_RISCV_BRANCH") for off in (24, cap)],
               f"{name}: unexpected local branches")
    for off, expected in ((24, 0x01136063), (cap, 0x00736063 if name == BLOBS else 0x0072e063)):
        ac.require(struct.unpack_from("<I", code, off)[0] == expected, f"{name}: expected BLTU")
        code = code[:off] + struct.pack("<I", expected | 0x400) + code[off + 4:]
    ac.check_riscv_instruction_boundaries(code)
    return code


def wrapper(raw, name, isa, leaf):
    shape = {"arm64": slot.arm_wrapper, "x86_64": slot.x86_wrapper, "riscv64": slot.rv_wrapper}[isa]
    prologue, out, _, _, _ = shape(raw, name)
    fields = [(168, 0)]
    if leaf == BLOBS:
        fields.extend([(0x670, 16), (0x3a8, 24)])
    if isa == "x86_64":
        enc = slot.x86_stack
        before = enc(0x89, 0, out + 8)
        for source, dest in fields:
            before += bytes.fromhex("488b8b") + slot.u32(source) + enc(0x89, 1, out + dest)
        before += enc(0x8d, 7, out) + enc(0x8d, 6, out + 32)
        after = enc(0x8b, 0, out + 32)
    elif isa == "arm64":
        enc = slot.arm_stack
        before = enc(0xf9000000, 0, out + 8)
        for source, dest in fields:
            before += slot.u32(0xf9400269 | ((source // 8) << 10)) + enc(0xf9000000, 9, out + dest)
        before += slot.u32(0x910003e0 | (out << 10)) + slot.u32(0x910003e1 | ((out + 32) << 10))
        after = enc(0xf9400000, 0, out + 32)
    else:
        before = slot.rv_store(10, out + 8)
        for source, dest in fields:
            before += slot.u32(0x4b283 | (source << 20)) + slot.rv_store(5, out + dest)
        before += slot.rv_stack_address(out, 10) + slot.rv_stack_address(out + 32)
        after = slot.rv_load(10, out + 32)
    return prologue, out + 32, before, after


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

            leaves = {name: entry(name) for name in (BLOBS, BLOCKS)}
            verified = {name: [] for name in leaves}
            for caller, expected in CALLS.items():
                symbol = obj.functions[caller]
                start = entry(caller)
                text = read(start, symbol.size)
                sites = []
                for name, leaf in leaves.items():
                    frame, out, before, after = wrapper(ac.chunk(obj.text, symbol.offset, symbol.size), caller, isa, name)
                    ac.require(text.startswith(frame), f"{path}: {caller} frame changed")
                    setup = slot.locate(text, before, 1)
                    actual = slot.decoded_calls(isa, text, start, leaf)
                    ac.require(actual == setup, f"{path}: {caller} transfers {actual} to {name}, setups {setup}")
                    sites.extend((off, name) for off in setup)
                sites.sort()
                ac.require(tuple(fn for _, fn in sites) == expected, f"{path}: {caller} sites {sites}")
                for off, name in sites:
                    site = start + off
                    resume = site + slot.CALL_BYTES[isa]
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == leaves[name] and read(resume, len(after)) == after,
                               f"{path}: {caller} wrong destination or restore")
                    ac.require(isa != "riscv64" or (site + disp) % 2 == 0, "odd JALR address")
                    verified[name].append(dict(caller=caller, entry=start, site=site, resume=resume,
                                               displacement=disp, operand=operand.hex(), output_offset=out))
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
        for name in (BLOBS, BLOCKS):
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
