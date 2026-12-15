#!/usr/bin/env python3
"""Bind the App line append helper and all production calls to executable bytes."""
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

from check_sha256_at_linked import patch_local

LEAF = "lantern_app_line_text"
ANCHOR = "lantern_app_main"
BRANCHES = [(16, 24), (24, 72)]


def callers(isa):
    counts = dict(line_u64=1, line_hex=1, line_end=1, log_work=6, line_path=1, read=2,
                  checkpoint=2, fail_status=2, no_memory=1, start=7, db_custody=2, db_write=2,
                  db_state=2, step=2, boot_nodes=2, net=3, engine_conf=3, builder_conf=1,
                  line_base64url=1, dv_start=2, discv5=2, line_ip4=1, multiaddr=4,
                  api_start=6, met_start=4, loop=5, main=1)
    if isa == "arm64":
        del counts["no_memory"]
        counts.update(start=8, db_fit=1, dv_start=3, net=4, api_start=7, met_start=5)
    return {"lantern_app_" + k: v for k, v in counts.items()}


TARGETS = tuple(f"{os}-{isa}" for isa, systems in ac.OSES.items() for os in systems)
CALL_SIZE = {"x86_64": 5, "arm64": 4, "riscv64": 8}

# Split off the low three bits of the source, then address the descriptor
# at App + 4160 and the borrowed line state at App + 4192.
SETUP = {
    "x86_64": "4889f8 83e007 4883e7f8 488d9360100000 488942e0 488972e8 488d72e0",
    "arm64": "09084092 00f07d92 100c82d2 6202108b 49043ea9 418000d1",
    "riscv64": "93727500 6199 8568 93880806 33861401 233056fe 2334b6fe 930506fe",
}


def model_bytes(target, preset, name):
    code, relocs = function_image(target, preset, None, name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    ac.require(relocs == [(off, f".local+{to:#x}", "R_RISCV_BRANCH") for off, to in BRANCHES],
               f"{name}: unexpected local branches")
    code = bytearray(code)
    for off, to in BRANCHES:
        patch_local(code, off, "R_RISCV_BRANCH", to)
    ac.check_riscv_instruction_boundaries(code)
    return bytes(code)


def resolve(symbols, name, binary):
    found = symbols.get(name, set())
    ac.require(len(found) == 1, f"{binary}: expected one linked {name} symbol")
    return next(iter(found))


def locate(isa, read, caller, extent, name, leaf, needed):
    setup = bytes.fromhex(SETUP[isa])
    raw = read(caller, extent)
    expected = needed
    ac.require(raw.count(setup) == expected, f"{name}: expected {expected} line append setups")
    calls = []
    offset = 0
    for _ in range(expected):
        offset = raw.index(setup, offset) + len(setup)
        site = caller + offset
        resume = site + CALL_SIZE[isa]
        ac.require(resume <= caller + extent, f"{name}: truncated call")
        dest, displacement, _ = signed_call(isa, read, site, int(isa == "x86_64"))
        ac.require(dest == leaf, f"{name} at {site:#x}: branch to {dest:#x}, expected {leaf:#x}")
        calls.append(dict(caller=name, entry=caller, site=site, resume=resume, slice_offset=4160, line_offset=4192,
                          call_bytes=read(site, CALL_SIZE[isa]).hex(), displacement=displacement))
    ac.require(len(calls) == needed, f"{name}: expected {needed} calls to {leaf:#x}")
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
                                    name, leaf, needed))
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
