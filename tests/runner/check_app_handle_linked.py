#!/usr/bin/env python3
"""Bind both App connection handle helpers and all their production calls to executable bytes."""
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

ENGINE = "lantern_app_engine_handle"
ANCHOR = "lantern_app_main"
BUILDER = "lantern_app_builder_handle"


def callers(function):
    if function == ENGINE:
        return {"lantern_app_engine_send": 1, "lantern_app_engine_request": 1, "lantern_app_engine_event": 1}
    ac.require(function == BUILDER, f"unknown connection helper {function}")
    return {"lantern_app_builder_request": 1, "lantern_app_builder_due": 2}


TARGETS = tuple(f"{os}-{isa}" for isa, systems in ac.OSES.items() for os in systems)
CALL_SIZE = {"x86_64": 5, "arm64": 4, "riscv64": 8}

# Read App.p2p_config + 88, append the relative slot and generation,
# then pass the frame-local record and its adjacent output word.
SETUP = {
    "x86_64": (
        "488b83b8090000 488b4058 4889442420 48c744242800000000 488b83d0090000 4889442430 488d7c2420 488d742438",
        "488b83b8090000 488b4058 4889442420 498d442401 4889442428 498b4508 4889442430 488d7c2420 488d742438",
        "488b442438",
    ),
    "arm64": (
        "69de44f9 292d40f9 e97f06a9 69ea44f9 e93b00f9 e0830191 e1e30191",
        "69de44f9 292d40f9 aa060091 e92b06a9 c90640f9 e93b00f9 e0830191 e1e30191",
        "e03f40f9",
    ),
    "riscv64": (
        "8568 9388889b a698 83b20800 83b28205 16e0 02e4 8568 9388089d a698 83b20800 16e8 0a85 2c08",
        "8568 9388889b a698 83b20800 83b28205 16e0 93821900 16e4 83328a00 16e8 0a85 2c08",
        "6265",
    ),
}


def model_bytes(target, preset, function):
    body, relocations = function_image(target, preset, None, function)
    ac.require(not relocations, f"{target}: unexpected {function} relocations")
    return body


def resolve(symbols, name, binary):
    found = symbols.get(name, set())
    ac.require(len(found) == 1, f"{binary}: expected one linked {name} symbol")
    return next(iter(found))


def locate(isa, read, caller, extent, name, leaf, function, needed):
    setup = bytes.fromhex(SETUP[isa][int(function == BUILDER)])
    reload_word = bytes.fromhex(SETUP[isa][2])
    raw = read(caller, extent)
    ac.require(raw.count(setup) == needed, f"{name}: expected {needed} connection records")
    calls = []
    offset = 0
    for _ in range(needed):
        offset = raw.index(setup, offset) + len(setup)
        site = caller + offset
        resume = site + CALL_SIZE[isa]
        ac.require(resume + len(reload_word) <= caller + extent and read(resume, len(reload_word)) == reload_word,
                   f"{name}: missing handle reload")
        dest, displacement, _ = signed_call(isa, read, site, int(isa == "x86_64"))
        ac.require(dest == leaf, f"{name} at {site:#x}: branch to {dest:#x}, expected {leaf:#x}")
        calls.append(dict(caller=name, entry=caller, site=site, resume=resume, record_size=24,
                          call_bytes=read(site, CALL_SIZE[isa]).hex(), displacement=displacement))
    return calls


def check_target(directory, target, nm="llvm-nm", bodies=False, function=ENGINE):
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
            for name, needed in callers(function).items():
                # The accelerated anchor is exported as lx_lantern_app_main.
                # On COFF its bytes may be included in the preceding symbol.
                if name == ANCHOR:
                    extent = len(obj.text) - obj_anchor
                else:
                    sym = obj.functions[name]
                    extent = min(sym.size, obj_anchor - sym.offset) if sym.offset < obj_anchor else sym.size
                sites.extend(locate(isa, read, linked(name), extent,
                                    name, leaf, function, needed))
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
            entries.append(dict(profile=variant, address=leaf, anchor=anchor, modeled_bias=bias,
                                body_sha256=hashlib.sha256(body).hexdigest(), calls=sites))
        if function in symbols:
            ac.require({x["address"] for x in entries} == symbols[function], f"{app}: unbound {function} entry")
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
    for function in (ENGINE, BUILDER):
        for report in check_target(args.directory, args.target, args.nm, args.write_bodies, function):
            print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
