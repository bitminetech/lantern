#!/usr/bin/env python3
"""Bind the anchor history growth decision and all production calls to executable bytes."""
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

LEAF = "lantern_app_db_fit"
ANCHOR = "lantern_app_main"
GROW = "lantern_app_grow"
SCAN = "lantern_app_db_scan_all"


def callers(isa):
    return {"lantern_app_start": 1}


TARGETS = tuple(f"{os}-{isa}" for isa, systems in ac.OSES.items() for os in systems)
CALL_SIZE = {"x86_64": 5, "arm64": 4, "riscv64": 8}

# Each row covers the fixed history span and view construction, the checked
# request dispatch and doubling guard, then the grow status and retry edge.
# Independently resolve the three calls in each executable profile.
LOOP = {
    "x86_64": (
        "488b83900f0000 480383f00d0000 0f8284030000 488b8bb8080000 488b91d0010000 "
        "482b441108 0f826b030000 4889442430 488b83f80d0000 4889442420 488b83f00d0000 "
        "4889442428 488d7c2420 488d742438",
        "4885c0 0f8536030000 488b442438 4885c0 7433 4883f801 be50000000 b958000000 "
        "480f45f1 4883bc33a00d000000 0f8e0b030000 31ff",
        "4885c0 0f85fb020000 eb93"),
    "arm64": (
        "69ca47f9 6afa46f9 29010aab 02170054 6a5e44f9 4be940f9 4a010b8b 4a0540f9 "
        "29010aeb 43160054 e93b00f9 69fe46f9 6afa46f9 e92b06a9 e0830191 e1e30191",
        "401500b5 e93f40f9 a90100b4 3f0500f1 010a80d2 0a0b80d2 21008a9a 6a823691 "
        "496961f8 3f0100f1 0d140054 000080d2",
        "a01300b5 ecffff17"),
    "riscv64": (
        "8568 938808f9 a698 83b20800 8568 938808df a698 03b30800 9a92 63e5623c "
        "8568 9388888b a698 03b30800 8333031d 1e93 03338300 63e8623a b3826240 16e8 "
        "8568 938888df a698 83b20800 8568 938808df a698 03b30800 16e0 1ae4 0a85 2c08",
        "631f0536 e262 638b0202 0543 93050005 63846200 93058005 8568 938808da "
        "33831401 2e93 83320300 635b5034 0145",
        "63140534 79bf"),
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


def locate(isa, read, caller, extent, name, leaf, needed, grow, scan):
    raw = read(caller, extent)
    offsets = decoded_calls(isa, raw, caller, leaf)
    ac.require(len(offsets) == needed == 1, f"{name}: unexpected fit calls")
    pos = offsets[0]
    site = caller + pos
    length = CALL_SIZE[isa]
    setup, dispatch, retry = map(bytes.fromhex, LOOP[isa])
    ac.require(pos >= len(setup) and raw[pos-len(setup):pos] == setup,
               f"{name}: wrong history span or capacity inputs")
    resume = pos + length
    ac.require(raw.startswith(dispatch, resume), f"{name}: wrong growth decision transfer")
    grow_site = resume + len(dispatch)
    ac.require(raw.startswith(retry, grow_site + length), f"{name}: wrong growth retry")
    scan_site = grow_site + length + len(retry)
    for callee, off in ((grow, grow_site), (scan, scan_site)):
        ac.require(off in decoded_calls(isa, raw, caller, callee),
                   f"{name}: wrong growth or scan call at {caller + off:#x}")
    return [dict(caller=name, entry=caller, site=site, resume=caller + resume,
                 grow=grow, scan=scan, target=leaf)]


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
                                    name, leaf, needed, linked(GROW), linked(SCAN)))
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
