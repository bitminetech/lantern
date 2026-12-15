#!/usr/bin/env python3
"""Bind the DbRecord validator and the two transfers from the App mapping path."""
import argparse
import hashlib
import struct
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
import check_node_store_slot_linked as slot
from check_active_validator_indices_link import executable_mappings
from check_get_seed_linked import function_image, signed_call
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses

LEAF = "lantern_app_db_record"
ANCHOR = "lantern_app_main"
CALLER = "lantern_app_work_data"


TARGETS = tuple(f"{os}-{isa}" for isa, systems in ac.OSES.items() for os in systems)
CALL_SIZE = {"x86_64": 5, "arm64": 4, "riscv64": 8}

# Load the mapping extent, store the offset and extent in order, and pass
# separate stack addresses for the bounds and the returned ByteList offset.
SETUP = {
    "x86_64": ("498b4610 4c896c2420 4889442428 488d7c2420 488d542430", "488b4c2430 4885c9"),
    "arm64": ("490b40f9 f72706a9 e0830191 e2c30191", "e93b40f9"),
    "riscv64": ("83320b01 52e0 16e4 0a85 1008", "c262"),
}


def model_bytes(target, preset, function):
    code, relocs = function_image(target, preset, None, function)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{function}: unexpected relocations")
        return code
    branches = [(16, 0x00736063), (32, 0x01c36063), (60, 0x00031063)]
    ac.require(relocs == [(i, ".local+0x44", "R_RISCV_BRANCH") for i, _ in branches],
               f"{function}: wrong branch relocations")
    data = bytearray(code)
    for i, opcode in branches:
        ac.require(struct.unpack_from("<I", code, i)[0] == opcode, f"wrong branch at {i}")
        delta = 68 - i
        bits = ((delta >> 5) << 25) | (((delta >> 1) & 15) << 8)
        struct.pack_into("<I", data, i, opcode | bits)
    ac.check_riscv_instruction_boundaries(data)
    return bytes(data)


def resolve(symbols, name, binary):
    found = symbols.get(name, set())
    ac.require(len(found) == 1, f"{binary}: expected one linked {name} symbol")
    return next(iter(found))


def locate(isa, read, caller, extent, leaf):
    raw = read(caller, extent)
    setup, result = map(bytes.fromhex, SETUP[isa])
    offsets = sorted(slot.decoded_calls(isa, raw, caller, leaf))
    ac.require(len(offsets) == 2, f"{CALLER}: expected initial and retry transfers")
    calls = []
    for offset in offsets:
        site = caller + offset
        resume = site + CALL_SIZE[isa]
        ac.require(offset >= len(setup) and raw[offset-len(setup):offset] == setup,
                   f"{CALLER}: wrong bounds setup at {site:#x}")
        ac.require(resume+len(result) <= caller+extent and read(resume, len(result)) == result,
                   f"{CALLER}: wrong result load at {resume:#x}")
        dest, displacement, _ = signed_call(isa, read, site, int(isa == "x86_64"))
        ac.require(dest == leaf, f"{CALLER}: wrong target at {site:#x}")
        if isa == "riscv64":
            ac.require((site + displacement) % 2 == 0, "unaligned JALR")
        calls.append(dict(caller=CALLER, entry=caller, site=site, resume=resume,
                          call_bytes=read(site, CALL_SIZE[isa]).hex(), displacement=displacement))
    return calls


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
            entries.append(dict(profile=variant, address=leaf, anchor=anchor, modeled_bias=bias,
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
