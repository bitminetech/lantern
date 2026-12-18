#!/usr/bin/env python3
"""Bind the BufferId removal, lookup and release and all production calls to executable bytes."""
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

LEAF = "lantern_app_buf_drop"
ANCHOR = "lantern_app_main"
FIND = "lantern_app_buf_find"


def callers(isa):
    return {"lantern_app_actions": 1}


TARGETS = tuple(f"{os}-{isa}" for isa, systems in ac.OSES.items() for os in systems)
CALL_SIZE = {"x86_64": 5, "arm64": 4, "riscv64": 8}

# From the final lookup to the removal call, then to unmap. This includes
# the missing-id exit, saved address and extent, selected byte offset,
# count and table arguments, and the success test before releasing memory.
DROP = {
    "arm64": (
        "e93f40f93f0500b18000005460fe47f90a0380d220010a9b000800b462fe47f9090002cb0aac40a9"
        "e93300f9eaaf06a9e0830191100082d26102108b",
        "c00600b5e0a30191e1c30191"),
    "x86_64": (
        "488b4c243831c04883f9ff740b486bc118480383f80f00004885c00f8414010000488b480848894c2428488b4810"
        "48894c2430488b93f80f00004829d04889442420488d7c2420488db300100000",
        "4885c00f85d9000000488d7c2428488d742430"),
    "riscv64": (
        "e2627d53638b62006143b38262028568e118a69803b508001695630105128568e118a69803b60800"
        "b302c540033385008333050116e01ae41ee80a858568b3851401",
        "6de928000c08"),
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


def locate(isa, read, caller, extent, name, leaf, needed, linked, symbols):
    raw = read(caller, extent)
    length = CALL_SIZE[isa]
    calls = decoded_calls(isa, raw, caller, leaf)
    ac.require(len(calls) == needed == 1, f"{name}: unexpected removal calls")
    setup, release = map(bytes.fromhex, DROP[isa])
    pos = calls[0]
    lookup = pos - len(setup) - length
    unmap = pos + length + len(release)
    ac.require(lookup in decoded_calls(isa, raw, caller, linked(FIND)) and
               raw[lookup+length:pos] == setup, f"{name}: unexpected lookup or removal arguments")
    target = resolve(symbols, "lantern_shell_unmap", name)
    ac.require(unmap in decoded_calls(isa, raw, caller, target) and
               raw[pos+length:unmap] == release, f"{name}: unexpected mapping release")
    site = caller + pos
    return [dict(caller=name, entry=caller, site=site, resume=site+length,
                 lookup=caller+lookup, unmap=caller+unmap, target=leaf)]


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
                                    name, leaf, needed, linked, symbols))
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
