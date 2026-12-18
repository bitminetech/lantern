#!/usr/bin/env python3
"""Bind the history sizing and file discovery loop and all production calls to executable bytes."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_active_validator_indices_link import executable_mappings
from check_get_seed_linked import function_image
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses

from check_node_store_slot_linked import decoded_calls

LEAF = "lantern_app_db_history"
ANCHOR = "lantern_app_main"
START = "lantern_app_db_start"
PROBE = "lantern_app_db_exists"


def callers(isa):
    return {"lantern_app_start": 1}


TARGETS = tuple(f"{os}-{isa}" for isa, systems in ac.OSES.items() for os in systems)
CALL_SIZE = {"x86_64": 5, "arm64": 4, "riscv64": 8}

# From db_start through capacity installation, split at both file probes
# and the sizing call. These bytes include the range checks, stack slots,
# loop edges, status test and power-of-two root capacity selection.
LOOP = {
    "arm64": (
        "3f0700f141050054757247f9b5fe4dd3a90a009129fd71d3092100b5f60315aa140080d29f0215ebe8000054e00314aa",
        "600000b594060091faffff17f60314aaf70315aab4060091e00314aa",
        "e00000b4890a009129fd71d3c91e00b5f70314aa94060091f8ffff17f75b06a9e0830191e1c30191",
        "c01d00b5ea2747a96aca07f969fa06f92af97fd34b11c0da0c0880d28b010bcb2c0080d28a21cb9a6afe06f9"),
    "x86_64": (
        "48833c24010f85b60000004c8ba3e00e000049c1ec0d498d44240248c1e8310f850d0500004d89e531ed4c39e577154889ef",
        "4885c0750548ffc5ebe94989ed4d89e6498d6c24014889ef",
        "4885c07416488d450248c1e8310f85cb0400004989ee48ffc5ebdd4c897424204c896c2428488d7c2420488d742430",
        "4885c00f85a1040000488b442430488983900f0000488b442438488983f00d00004801c0480fbdc8ffc1b80100000048d3e0"
        "488983f80d0000"),
    "riscv64": (
        "854263935b0a8568938808eea69883b9080093d9d9009382290093d21203639702544e8a014963eb29014a85",
        "19e10509fdb74a8ace8a138919004a85",
        "11c99302290093d21203639b0250ca8a0509d5b756e052e40a850c08",
        "631e054ec2628568938808f9a69823b05800e2628568938808dfa69823b058008602054363e462000603edbf8568938888df"
        "a69823b06800"),
}


def model_bytes(target, preset, name):
    code, relocs = function_image(target, preset, None, name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


def resolve(symbols, name, binary):
    found = symbols.get(name, set())
    ac.require(len(found) == 1, f"{binary}: expected one linked {name} symbol")
    return next(iter(found))


def locate(isa, read, caller, extent, name, leaf, needed, start, probe):
    raw = read(caller, extent)
    offsets = decoded_calls(isa, raw, caller, leaf)
    begins = decoded_calls(isa, raw, caller, start)
    probes = decoded_calls(isa, raw, caller, probe)
    ac.require(len(offsets) == needed == 1 and len(begins) == 1 and len(probes) == 2,
               f"{name}: unexpected history calls")
    length = CALL_SIZE[isa]
    positions = begins + probes + offsets
    for i, block in enumerate(map(bytes.fromhex, LOOP[isa])):
        lo = positions[i] + length
        hi = positions[i+1] if i < 3 else lo + len(block)
        ac.require(raw[lo:hi] == block, f"{name}: changed history loop at {caller+lo:#x}")
    site = caller + offsets[0]
    return [dict(caller=name, entry=caller, site=site, resume=site+length,
                 probes=[caller+p for p in probes], target=leaf)]


def check_target(directory, target, nm="llvm-nm", bodies=False, function=LEAF):
    os_name, isa = target.split("-", 1)
    profiles = ("",) if isa == "riscv64" else ("", "lx_")
    extension = ".exe" if os_name == "windows" else ""
    reports = []
    for preset in ac.PRESETS:
        app = directory / f"lantern-{preset}{extension}"
        data = app.read_bytes()
        symbols = symbol_addresses(app, nm)
        mappings = list(executable_mappings(data, os_name, isa))
        body = model_bytes(target, preset, function)

        def read(address, size):
            found = [pos + address - base for base, extent, pos in mappings
                     if base <= address and address + size <= base + extent]
            ac.require(len(found) == 1, f"{app}: no unique RX mapping for {address:#x}+{size:#x}")
            return ac.chunk(data, found[0], size)

        entries = []
        for profile in profiles:
            obj = archive_object(directory, preset, profile, "app", os_name, isa)
            anchor = resolve(symbols, profile + ANCHOR, app)
            obj_anchor = obj.text_labels[profile + ANCHOR]

            def linked(name):
                if name == ANCHOR:
                    return anchor
                if isa == "riscv64":
                    return resolve(symbols, name, app)
                return anchor + obj.functions[name].offset - obj_anchor

            leaf = linked(function)
            ac.require(read(leaf, len(body)) == body, f"{app}: linked {profile}{function} differs")
            sites = []
            for name, needed in callers(isa).items():
                # The accelerated anchor is exported as lx_lantern_app_main.
                # On COFF its bytes may be included in the preceding symbol.
                if name == ANCHOR:
                    extent = len(obj.text) - obj_anchor
                else:
                    sym = obj.functions[name]
                    extent = min(sym.size, obj_anchor - sym.offset) if sym.offset < obj_anchor else sym.size
                sites.extend(locate(isa, read, linked(name), extent,
                                    name, leaf, needed, linked(START), linked(PROBE)))
            first = min(leaf, *(x["site"] for x in sites))
            last = max(leaf + len(body), *(x["resume"] for x in sites))
            bias = 0
            if isa == "x86_64":
                ac.require(0 < first < last < 2**47, f"{app}: noncanonical placement")
            elif isa == "arm64":
                ac.require(leaf % 4 == 0 and all(x["resume"] % 4 == 0 for x in sites),
                           f"{app}: unaligned placement")
            else:
                bias = 0 if leaf >= 0x80000000 else 0x80000000
                ac.require(0x80000000 <= first + bias < last + bias < 0x100000000
                           and leaf % 4 == 0 and all(x["resume"] % 2 == 0 for x in sites),
                           f"{app}: outside the modeled Sail RAM")
            variant = "lx" if profile else "scalar"
            if bodies:
                (directory / f"{function.removeprefix('lantern_').replace('_', '-')}-{preset}-{variant}.bin").write_bytes(body)
            entries.append(dict(name=function, profile=variant, address=leaf, anchor=anchor, modeled_bias=bias,
                                body_sha256=hashlib.sha256(body).hexdigest(), calls=sites))
        if function in symbols:
            ac.require({x["address"] for x in entries} == symbols[function], f"{app}: unbound {function} entry")
        reports.append(dict(target=target, binary=app.name, preset=preset, bindings=entries,
                            sha256=hashlib.sha256(data).hexdigest(), executable_mappings=mappings))
    return reports


def main(function=LEAF):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--target", required=True, choices=TARGETS)
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--write-bodies", action="store_true")
    args = parser.parse_args()
    for report in check_target(args.directory, args.target, args.nm, args.write_bodies, function):
        print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
