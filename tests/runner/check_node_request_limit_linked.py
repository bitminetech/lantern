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

PAYLOADS = "lantern_node_max_payloads"
COLUMNS = "lantern_node_max_columns"
CALLS = {
    "lantern_node_request": (PAYLOADS, PAYLOADS, COLUMNS, COLUMNS),
    "lantern_node_envelope_fetch": (PAYLOADS,),
}


def image(target, preset, name):
    code, relocs = function_image(target, preset, None, name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    ac.require(relocs == [(16, ".local+0x16", "R_RISCV_BRANCH")],
               f"{name}: unexpected local branch")
    ac.require(struct.unpack_from("<I", code, 16)[0] == 0x00a2f063, "expected BGEU t0,a0,+0")
    # B-type imm[4:1] gets 3, branch from byte 16 to byte 22.
    code = code[:16] + struct.pack("<I", 0x00a2f363) + code[20:]
    ac.check_riscv_instruction_boundaries(code)
    return code


def wrapper(raw, name, isa):
    shape = {"arm64": slot.arm_wrapper, "x86_64": slot.x86_wrapper, "riscv64": slot.rv_wrapper}[isa]
    prologue, out, _, _, _ = shape(raw, name)
    # The current-slot result and save area are idle at each request-limit call.
    if isa == "x86_64":
        enc = slot.x86_stack
        before = enc(0x89, 7, out + 8) + enc(0x89, 6, out + 16)
        before += bytes.fromhex("488dbba8000000") + enc(0x8d, 6, out)
        after = enc(0x8b, 0, out) + enc(0x8b, 7, out + 8) + enc(0x8b, 6, out + 16)
    elif isa == "arm64":
        enc = slot.arm_stack
        before = enc(0xf9000000, 1, out + 8) + slot.u32(0x9102a260) + slot.u32(0x910003e1 | (out << 10))
        after = enc(0xf9400000, 0, out) + enc(0xf9400000, 1, out + 8)
    else:
        before = slot.rv_store(11, out + 8) + slot.u32(0x0a848513) + slot.rv_stack_address(out)
        after = slot.rv_load(10, out) + slot.rv_load(11, out + 8)
    return prologue, out, before, after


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

            leaves = {name: entry(name) for name in (COLUMNS, PAYLOADS)}
            verified = {name: [] for name in leaves}
            for caller, expected in CALLS.items():
                symbol = obj.functions[caller]
                start = entry(caller)
                frame, out, before, after = wrapper(ac.chunk(obj.text, symbol.offset, symbol.size), caller, isa)
                text = read(start, symbol.size)
                ac.require(text.startswith(frame), f"{path}: {caller} frame changed")
                sites = slot.locate(text, before, 1)
                ac.require(len(sites) == len(expected), f"{path}: {caller} setups at {sites}, output {out}")
                for name, leaf in leaves.items():
                    actual = slot.decoded_calls(isa, text, start, leaf)
                    ac.require(actual == [s for s, fn in zip(sites, expected) if fn == name],
                               f"{path}: {caller} unexpected transfers to {name}")
                for off, name in zip(sites, expected):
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
                    ac.require(leaf % 4 == 0 and 0x80000000 <= leaf + bias <= 0x100000000 - 28,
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
        for name in (COLUMNS, PAYLOADS):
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
