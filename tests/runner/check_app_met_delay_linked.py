#!/usr/bin/env python3
"""Bind the message delay computation and all production calls to executable bytes."""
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


LEAF = "lantern_app_met_delay"
ANCHOR = "lantern_app_main"
PUBLISH = "lantern_app_met_obs"


def callers(isa):
    return {"lantern_app_met_work": 2}


TARGETS = tuple(f"{os}-{isa}" for isa, systems in ac.OSES.items() for os in systems)
CALL_SIZE = {"x86_64": 5, "arm64": 4, "riscv64": 8}

# Read the slot from the event root or the block message, then transfer
# slot, duration and both Store times into a four-word stack view. Check
# success and route the sample to the matching delay histogram.
TRANSFERS = {
    "x86_64": (
        ("488b7558", "4885c0 0f85b6020000 bfc0010000"),
        ("488b740864", "4885c0 0f85f2010000 bf30020000"),
    ),
    "arm64": (
        ("e12e40f9", "001500b5 003880d2"),
        ("414146f8", "e00f00b5 004680d2"),
    ),
    "riscv64": (
        ("83b58a05", "6317052a 1305001c"),
        ("83354306", "631a051e 13050023"),
    ),
}
BUFFERS = {
    "x86_64": ("4889742420 488b8368010000 4889442428 488b8ba8080000 488b4108 "
               "4889442430 488b4110 4889442438 488d7c2420 488d742440", "be02000000 488b542440 48897424304889542438488dbc3b38380000488d742430488d542438"),
    "arm64": ("6ab640f9 e12b06a9 695644f9 2a0540f9 2b0940f9 ea2f07a9 e0830191 e1030291",
              "410080d2 e24340f9 e10b07a9100787d26902108b2001008be1c30191e2e30191"),
    "riscv64": ("2ee0 03b38416 1ae4 8568 9388888a a698 83b20800 03b38200 "
                "1ae8 03b30201 1aec 0a85 0c10", "8945 0276 2ee832ec916893888883b382140116950c083008"),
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


def locate(isa, read, caller, extent, name, leaf, needed, publish, preset):
    entries = TRANSFERS[isa]
    if isa == "riscv64" and preset == "minimal":
        # The minimal build has a two-byte shorter instruction before the common exit.
        entries = (("83b58a05", "6316052a 1305001c"), ("83354306", "6319051e 13050023"))
    calls = []
    for fields, status in entries:
        setup = bytes.fromhex(fields + " " + BUFFERS[isa][0])
        result = bytes.fromhex(status + " " + BUFFERS[isa][1])
        calls.extend(locate_one(isa, read, caller, extent, name, leaf, publish, setup, result))
    ac.require(len(calls) == needed, f"{name}: missing delay sample transfer")
    return calls


def locate_one(isa, read, caller, extent, name, leaf, publish, setup, result):
    raw = read(caller, extent)
    calls = []
    offset = 0
    while True:
        match = raw.find(setup, offset)
        if match < 0:
            break
        offset = match + len(setup)
        after = offset + CALL_SIZE[isa]
        if raw[after:after + len(result)] != result:
            continue
        site = caller + offset
        resume = site + CALL_SIZE[isa]
        ac.require(resume <= caller + extent, f"{name}: truncated call")
        dest, displacement, _ = signed_call(isa, read, site, int(isa == "x86_64"))
        ac.require(dest == leaf, f"{name} at {site:#x}: branch to {dest:#x}, expected {leaf:#x}")
        actual = read(resume, len(result))
        ac.require(actual == result, f"{name}: unexpected delay status or result transfer {actual.hex()}")
        submit = resume + len(result)
        ac.require(submit + CALL_SIZE[isa] <= caller + extent, f"{name}: truncated observation transfer")
        entry, _, _ = signed_call(isa, read, submit, int(isa == "x86_64"))
        ac.require(entry == publish, f"{name}: wrong observation destination {entry:#x}")
        calls.append(dict(caller=name, entry=caller, site=site, resume=resume,
                          observation_site=submit, observation_entry=entry, status_bytes=actual.hex(),
                          call_bytes=read(site, CALL_SIZE[isa]).hex(), displacement=displacement))
    ac.require(len(calls) == 1, f"{name}: expected one call to {leaf:#x}")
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
                                    name, leaf, needed, linked(PUBLISH), preset))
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
