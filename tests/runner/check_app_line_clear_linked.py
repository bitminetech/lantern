#!/usr/bin/env python3
"""Bind the App line reset and its two production call sites to executable bytes."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_active_validator_indices_link import executable_mappings
from check_get_seed_linked import function_image, signed_call
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses

LEAF = "lantern_app_line_clear"
ANCHOR = "lantern_app_main"
CALLERS = ("lantern_app_discv5", "lantern_app_multiaddr")
TARGETS = tuple(f"{os}-{isa}" for isa, systems in ac.OSES.items() for os in systems)
CALL_SIZE = {"x86_64": 5, "arm64": 4, "riscv64": 8}

# Form a pointer to the line length at App + 4192. These instructions
# materialize that displacement from rbx, x19 or s1, respectively.
SETUP = {
    "x86_64": "488dbb60100000",
    "arm64": "100c82d2 6002108b",
    "riscv64": "8568 93880806 33851401",
}


def model_bytes(target, preset):
    body, relocations = function_image(target, preset, None, LEAF)
    ac.require(not relocations, f"{target}: unexpected clear leaf relocations")
    return body


def resolve(symbols, name, binary):
    found = symbols.get(name, set())
    ac.require(len(found) == 1, f"{binary}: expected one linked {name} symbol")
    return next(iter(found))


def locate(isa, read, caller, extent, index, leaf):
    setup = bytes.fromhex(SETUP[isa])
    raw = read(caller, extent)
    ac.require(raw.count(setup) == 1, f"{CALLERS[index]}: expected one complete line length setup")
    site = caller + raw.index(setup) + len(setup)
    resume = site + CALL_SIZE[isa]
    dest, displacement, _ = signed_call(isa, read, site, int(isa == "x86_64"))
    ac.require(dest == leaf, f"{CALLERS[index]} at {site:#x}: branch to {dest:#x}, expected {leaf:#x}")
    return dict(caller=CALLERS[index], entry=caller, site=site, resume=resume,
                line_length_offset=4192, call_bytes=read(site, CALL_SIZE[isa]).hex(), displacement=displacement)


def check_target(directory, target, nm="llvm-nm", bodies=False):
    os_name, isa = target.split("-", 1)
    profiles = ("",) if isa == "riscv64" else ("", "lx_")
    extension = ".exe" if os_name == "windows" else ""
    reports = []
    for preset in ac.PRESETS:
        app = directory / f"lantern-{preset}{extension}"
        data = app.read_bytes()
        symbols = symbol_addresses(app, nm)
        mappings = list(executable_mappings(data, os_name, isa))
        body = model_bytes(target, preset)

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
                if isa == "riscv64":
                    return resolve(symbols, name, app)
                return anchor + obj.functions[name].offset - obj_anchor

            leaf = linked(LEAF)
            ac.require(read(leaf, len(body)) == body, f"{app}: linked {profile}clear leaf differs")
            sites = [locate(isa, read, linked(name), obj.functions[name].size, i, leaf)
                     for i, name in enumerate(CALLERS)]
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
                (directory / f"app-line-clear-{preset}-{variant}.bin").write_bytes(body)
            entries.append(dict(profile=variant, address=leaf, anchor=anchor, modeled_bias=bias,
                                body_sha256=hashlib.sha256(body).hexdigest(), calls=sites))
        if LEAF in symbols:
            ac.require({x["address"] for x in entries} == symbols[LEAF], f"{app}: unbound {LEAF} entry")
        reports.append(dict(target=target, binary=app.name, preset=preset, bindings=entries,
                            sha256=hashlib.sha256(data).hexdigest(), executable_mappings=mappings))
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--target", required=True, choices=TARGETS)
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--write-bodies", action="store_true")
    args = parser.parse_args()
    for report in check_target(args.directory, args.target, args.nm, args.write_bodies):
        print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
