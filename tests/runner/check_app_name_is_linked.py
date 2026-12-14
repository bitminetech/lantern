#!/usr/bin/env python3
"""Bind the App byte comparison and its three production calls to executable bytes."""
import argparse
import hashlib
import json
import struct
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_active_validator_indices_link import executable_mappings
from check_get_seed_linked import function_image, signed_call
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses

LEAF = "lantern_app_name_is"
ANCHOR = "lantern_app_main"
CALLERS = ("lantern_app_boot_nodes", "lantern_app_engine_conf", "lantern_app_builder_conf")


TARGETS = tuple(f"{os}-{isa}" for isa, systems in ac.OSES.items() for os in systems)
CALL_SIZE = {"x86_64": 5, "arm64": 4, "riscv64": 8}

# Store both lengths, pass their address and the adjacent output,
# then reload the flag from the caller's own frame.
SETUP = {
    "x86_64": (
        ("4889742430 48c744243804000000 488d742430 488d4c2440", "488b442440"),
        ("4889742440 48c744244809000000 488d742440 488d4c2450", "488b442450"),
        ("4889742420 48c744242809000000 488d742420 488d4c2430", "488b442430"),
    ),
    "arm64": (
        ("830080d2 e9c30191 210d00a9 e10309aa 23410091", "e04340f9"),
        ("230180d2 e9030291 210d00a9 e10309aa 23410091", "e04b40f9"),
        ("230180d2 e9830191 210d00a9 e10309aa 23410091", "e03b40f9"),
    ),
    "riscv64": (
        ("9146 2ee8 36ec 0c08 1410", "0275"),
        ("a546 2ef0 36f4 0c10 1418", "4275"),
        ("a546 2ee0 36e4 8a85 1408", "4265"),
    ),
}


def image(target, preset, name):
    code, relocs = function_image(target, preset, None, name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    branches = [(8, 44, 0x00559063), (12, 52, 0x00058063), (24, 44, 0x00629063),
                (40, 12, 0x00000063), (48, 56, 0x00000063)]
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


def resolve(symbols, name, binary):
    found = symbols.get(name, set())
    ac.require(len(found) == 1, f"{binary}: expected one linked {name} symbol")
    return next(iter(found))


def locate(isa, read, caller, extent, name, leaf):
    setup, reload_word = map(bytes.fromhex, SETUP[isa][CALLERS.index(name)])
    raw = read(caller, extent)
    ac.require(raw.count(setup) == 1, f"{name}: expected one length record")
    site = caller + raw.index(setup) + len(setup)
    resume = site + CALL_SIZE[isa]
    ac.require(resume + len(reload_word) <= caller + extent and read(resume, len(reload_word)) == reload_word,
               f"{name}: missing flag reload")
    dest, displacement, _ = signed_call(isa, read, site, int(isa == "x86_64"))
    ac.require(dest == leaf, f"{name} at {site:#x}: branch to {dest:#x}, expected {leaf:#x}")
    return dict(caller=name, entry=caller, site=site, resume=resume, record_size=16,
                call_bytes=read(site, CALL_SIZE[isa]).hex(), displacement=displacement)


def check_target(directory, target, nm="llvm-nm", bodies=False):
    function = LEAF
    os_name, isa = target.split("-", 1)
    profiles = ("",) if isa == "riscv64" else ("", "lx_")
    extension = ".exe" if os_name == "windows" else ""
    reports = []
    for preset in ac.PRESETS:
        app = directory / f"lantern-{preset}{extension}"
        data = app.read_bytes()
        symbols = symbol_addresses(app, nm)
        mappings = list(executable_mappings(data, os_name, isa))
        body = image(target, preset, function)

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
            sites = [locate(isa, read, linked(name), obj.functions[name].size, name, leaf)
                     for name in CALLERS]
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
