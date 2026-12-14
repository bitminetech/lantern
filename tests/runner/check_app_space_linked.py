#!/usr/bin/env python3
"""Bind the App whitespace scan and both JWT parsing calls to executable bytes."""
import argparse
import hashlib
import json
import struct
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_node_store_slot_linked import decoded_calls
from check_active_validator_indices_link import executable_mappings
from check_get_seed_linked import function_image, signed_call
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses

LEAF = "lantern_app_space"
ANCHOR = "lantern_app_main"
CALLER = "lantern_app_engine_conf"


TARGETS = tuple(f"{os}-{isa}" for isa, systems in ac.OSES.items() for os in systems)
CALL_SIZE = {"x86_64": 5, "arm64": 4, "riscv64": 8}

# Look up APP_FILE, form both offsets from the data base, pass a separate
# output word, then restore the absolute cursor from its returned offset.
SETUP = {
    "x86_64": ("488bbb680d0000 4883c718 4c89f0 4829f8 4889442420 4c89f8 4829f8 4889442428 488d742420 488d542430",
               "4c8bb3680d0000 4983c618 4c03742430"),
    "arm64": ("60b646f9 00600091 e90200cb 0a0300cb e92b06a9 e1830191 e2c30191",
              "e93b40f9 77b646f9 f7620091 f702098b"),
    "riscv64": ("8568 938888d6 a698 03b50800 6105 b382aa40 3303ab40 16e0 1ae4 8a85 1008",
                "c262 8568 938888d6 a698 83ba0800 e10a 969a"),
}


def image(target, preset, name):
    code, relocs = function_image(target, preset, None, name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    branches = [(12, 64, 0x00628063),
                (24, 52, 0x00b38063),
                (32, 52, 0x00b38063),
                (40, 52, 0x00b38063),
                (48, 64, 0x00b39063),
                (60, 12, 0x00000063)]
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


def locate(isa, read, caller, extent, leaf):
    setup, reload_word = map(bytes.fromhex, SETUP[isa])
    raw = read(caller, extent)
    offsets = decoded_calls(isa, raw, caller, leaf)
    ac.require(len(offsets) == 2 and raw.count(setup) == 2, f"{CALLER}: expected two cursor checks")
    sites = []
    for off in offsets:
        site = caller + off
        resume = site + CALL_SIZE[isa]
        ac.require(off >= len(setup) and raw[off-len(setup):off] == setup, f"{CALLER}: wrong cursor arguments")
        ac.require(resume + len(reload_word) <= caller + extent and read(resume, len(reload_word)) == reload_word,
                   f"{CALLER}: missing cursor reload")
        dest, displacement, _ = signed_call(isa, read, site, int(isa == "x86_64"))
        ac.require(dest == leaf and (isa != "riscv64" or (site + displacement) % 2 == 0),
                   f"{CALLER}: wrong whitespace scan destination")
        sites.append(dict(caller=CALLER, entry=caller, site=site, resume=resume, record_size=16,
                          call_bytes=read(site, CALL_SIZE[isa]).hex(), displacement=displacement))
    return sites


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
            sites = locate(isa, read, linked(CALLER), obj.functions[CALLER].size, leaf)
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
