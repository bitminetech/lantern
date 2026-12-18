#!/usr/bin/env python3
"""Bind the BufferId table growth and migration and all production calls to executable bytes."""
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

LEAF = "lantern_app_buf_grow"
ANCHOR = "lantern_app_main"
FIND = "lantern_app_buf_find"
MAP = "lantern_app_map"


def callers(isa):
    return {"lantern_app_buf_add": 1}


TARGETS = tuple(f"{os}-{isa}" for isa, systems in ac.OSES.items() for os in systems)
CALL_SIZE = {"x86_64": 5, "arm64": 4, "riscv64": 8}

# From the lookup continuation through the table reload after unmap.
# Split at each direct call. Check full-table and overflow branches, both
# lengths, the copy before publication and the old mapping passed to unmap.
MIGRATION = {
    "arm64": (
        "e92740f93f0500b18000005460fe47f90a0380d220010a9be00500b56ce23f91892940a98b0940f95f010bebe3030054"
        "210500540b0500b4a9aa8ad2a9aaaaf2a9aacaf2a9aae0f27f0109eb48040054eb2b03a9e0c30091e1030191",
        "a00300b5e02740f9",
        "400300b4e01700f961fe47f9e11f00f9e22340f9",
        "e9ab42a94af97fd369fe07f96a0608f9e0e30091e1030191",
        "6ce23f91892940a9"),
    "x86_64": (
        "488b4c243831c04883f9ff740b486bc118480383f80f00004885c00f85e3000000488b8b00100000483b8b081000000f82"
        "9a0000000f85c90000004885c90f84c000000048b855555555555555054839c10f87ad00000048894c242048894c2428"
        "488d7c2420488d742430",
        "4885c00f858b000000488b7c2438",
        "4885c0747c48894424184889c7488bb3f80f00004889742428488b542430",
        "488b442418488983f80f000048d1a308100000488d7c2428488d742430",
        "488b8b00100000"),
    "riscv64": (
        "e2727d53638b62006143b38262028568e118a69803b5080016956de18568e118a69883b208008568a69803b308008568"
        "a108a69883b30800636c73086310730c638e030ab752550093825255b20293825255b20293825255b2029382525563ef7208"
        "1ef01af408100c18",
        "49e56275",
        "3dcd2aec8568e118a69883b508002ef44276",
        "e262027306038568e118a69823b058008568a108a69823b0680028100c18",
        "8568e118a69883b208008568a69803b30800"),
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
    copies = symbols.get("lantern_copy", set()) if isa == "riscv64" else {linked("lantern_copy")}
    calls = []
    for destinations in ({linked(FIND)}, {leaf}, {linked(MAP)}, copies, symbols.get("lantern_shell_unmap", set())):
        offsets = [off for target in destinations for off in decoded_calls(isa, raw, caller, target)]
        ac.require(len(offsets) == needed == 1, f"{name}: unexpected migration calls to {destinations}")
        calls.append(offsets[0])
    for i, block in enumerate(map(bytes.fromhex, MIGRATION[isa])):
        lo = calls[i] + length
        hi = calls[i+1] if i < 4 else lo + len(block)
        ac.require(raw[lo:hi] == block, f"{name}: changed table growth at {caller+lo:#x}")
    site = caller + calls[1]
    return [dict(caller=name, entry=caller, site=site, resume=site+length,
                 migration=[caller+p for p in calls], target=leaf)]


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
