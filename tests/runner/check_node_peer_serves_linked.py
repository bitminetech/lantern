#!/usr/bin/env python3
"""Verify each slot query and flag reload against the linked peer-serving predicate."""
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


SERVES = "lantern_node_peer_serves"
ENR = "lantern_node_enr"
LOOKUP = "lantern_node_lookup"
ASK = "lantern_node_sidecar_ask"
CALLS = {ENR: (SERVES,), LOOKUP: (SERVES,), ASK: (SERVES,)}
# Peer pointer, slot pointer, aligned output slot, then the flag reload.
SETUP = {
    ("x86_64", ENR): (232, "4c89e7488db424e0000000488d9424e8000000", "4885c00f85ea000000488b8424e8000000"),
    ("x86_64", LOOKUP): (40, "4c89e7488d742420488d542428", "4885c00f85b9000000488b442428"),
    ("x86_64", ASK): (136, "4c89e7488d742438488d942488000000", "488b842488000000"),
    ("arm64", ENR): (296, "e00315aae1830491e2a30491", "200300b5e09740f9"),
    ("arm64", LOOKUP): (104, "e00315aae1830191e2a30191", "200300b5e03740f9"),
    ("arm64", ASK): (200, "e00315aae1e30191e2230391", "e06740f9"),
    ("riscv64", ENR): (200, "4e858c01b001", "31e52e65"),
    ("riscv64", LOOKUP): (8, "4e858a853000", "31e52265"),
    ("riscv64", ASK): (104, "4e852c08b010", "2675"),
}


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, None, name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    branches = [(12, 48, 0x00028063), (24, 48, 0x0055e063),
                (36, 44, 0x00536063), (40, 48, 0x00b36063)]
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


def wrapper(caller, isa):
    offset, before, after = SETUP[isa, caller]
    return offset, bytes.fromhex(before), bytes.fromhex(after)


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
            anchor = prefix + slot.ANCHOR
            base = named(anchor) - obj.text_labels[anchor]

            def entry(name):
                if isa == "riscv64":
                    return named(name)
                return base + obj.functions[name].offset

            leaves = {name: entry(name) for name in (SERVES,)}
            verified = {name: [] for name in leaves}
            for caller, expected in CALLS.items():
                label = prefix + caller if prefix + caller in obj.text_labels else caller
                scalar = get_object(directory, preset, "", "common", os_name, isa)
                symbol = obj.functions[label] if label in obj.functions else scalar.functions[caller]
                start = named(caller) if isa == "riscv64" else base + obj.text_labels[label]
                if label in syms:
                    ac.require(start in syms[label], f"{path}: wrong {label} address")
                text = read(start, symbol.size)
                sites = []
                for name, leaf in leaves.items():
                    out, before, after = wrapper(caller, isa)
                    starts = slot.locate(text, before, {"x86_64": 1, "arm64": 4, "riscv64": 2}[isa])
                    ac.require(len(starts) == len(expected), f"{path}: {caller} wrong setup count for {name}")
                    setup = list(starts)
                    actual = slot.decoded_calls(isa, text, start, leaf)
                    ac.require(actual == setup, f"{path}: {caller} transfers {actual} to {name}, setups {setup}")
                    sites.extend((off, name) for off in setup)
                sites.sort()
                ac.require(tuple(fn for _, fn in sites) == expected, f"{path}: {caller} sites {sites}")
                for off, name in sites:
                    out, _, after = wrapper(caller, isa)
                    site = start + off
                    resume = site + slot.CALL_BYTES[isa]
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == leaves[name] and (not after or read(resume, len(after)) == after),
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
        for name in (SERVES,):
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
