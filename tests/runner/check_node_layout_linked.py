#!/usr/bin/env python3
"""Bind the checked room layout to both node constructors."""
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


FN = "lantern_node_layout"
CALLS = {"lantern_node_init": (FN,), "lantern_node_copy": (FN,)}
# Pass the room, address of the checked sizing result and destination, then propagate status.
SETUP = {
    "x86_64": (32, ("4889df488d7424204c89fa", "4889ef488d7424204c89e2"),
               ("4885c00f85ae010000", "4885c00f8564030000")),
    "arm64": (96, ("e00313aae1830191e20318aa", "e00314aae1830191e20315aa"),
              ("400a00b5", "a01600b5")),
    "riscv64": (0, ("26858a855a86", "4a858a854e86"), ("631c0514", "631f0538")),
}


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, None, name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    branches = [(8, 612, 0x00536063), (568, 604, 0x00030063), (600, 568, 0x00000063)]
    ac.require(relocs == [(i, f".local+0x{to:x}", "R_RISCV_BRANCH")
                          for i, to, op in branches],
               f"{name}: unexpected local branches")
    data = bytearray(code)
    for i, to, op in branches:
        ac.require(struct.unpack_from("<I", code, i)[0] == op, f"{name}: wrong branch at {i}")
        delta = to - i
        bits = (((delta >> 12) & 1) << 31 | ((delta >> 5) & 63) << 25 |
                ((delta >> 1) & 15) << 8 | ((delta >> 11) & 1) << 7)
        struct.pack_into("<I", data, i, op | bits)
    ac.check_riscv_instruction_boundaries(data)
    return bytes(data)


def wrapper(isa, caller, preset):
    offset, before, after = SETUP[isa]
    i = list(CALLS).index(caller)
    status = after[i]
    if isa == "riscv64" and i == 0 and preset == "minimal":
        status = "631a0514"
    return offset, bytes.fromhex(before[i]), bytes.fromhex(status)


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
            obj = get_object(directory, preset, prefix, "common", os_name, isa)

            scalar = get_object(directory, preset, "", "common", os_name, isa)
            anchor = "lantern_node_init"
            relative = scalar.functions[FN].offset - scalar.functions[anchor].offset
            leaves = {FN: named(FN) if isa == "riscv64" else named(prefix + anchor) + relative}
            verified = {name: [] for name in leaves}
            for caller, expected in CALLS.items():
                label = prefix + caller if prefix + caller in obj.text_labels else caller
                # LX symbol aliases have the scalar common object's function span.
                symbol = obj.functions[label] if label in obj.functions else scalar.functions[caller]
                start = named(prefix + caller)
                if label in syms:
                    ac.require(start in syms[label], f"{path}: wrong {label} address")
                text = read(start, symbol.size)
                sites = []
                for name, leaf in leaves.items():
                    out, before, after = wrapper(isa, caller, preset)
                    starts = slot.locate(text, before, {"x86_64": 1, "arm64": 4, "riscv64": 2}[isa])
                    ac.require(len(starts) == len(expected), f"{path}: {caller} wrong setup count for {name}")
                    setup = list(starts)
                    actual = slot.decoded_calls(isa, text, start, leaf)
                    ac.require(actual == setup, f"{path}: {caller} transfers {actual} to {name}, setups {setup}")
                    sites.extend((off, name) for off in setup)
                sites.sort()
                ac.require(tuple(fn for _, fn in sites) == expected, f"{path}: {caller} sites {sites}")
                for off, name in sites:
                    out, _, after = wrapper(isa, caller, preset)
                    site = start + off
                    resume = site + slot.CALL_BYTES[isa]
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == leaves[name] and (not after or read(resume, len(after)) == after),
                               f"{path}: {caller} wrong destination or restore")
                    ac.require(isa != "riscv64" or (site + disp) % 2 == 0, "odd JALR address")
                    verified[name].append(dict(caller=caller, entry=start, site=site, resume=resume,
                                               displacement=disp, operand=operand.hex(), size_offset=out))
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
        for name in (FN,):
            if name in syms:
                ac.require({x["address"] for x in entries if x["name"] == name} == (syms[name] | set(syms.get("lx_" + name, ()))),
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
