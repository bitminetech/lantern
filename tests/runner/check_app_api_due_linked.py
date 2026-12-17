#!/usr/bin/env python3
"""Bind the send window test and all production calls to executable bytes."""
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


LEAF = "lantern_app_api_due"
ANCHOR = "lantern_app_main"
PUBLISH = "lantern_app_api_note"


def callers(isa):
    return {"lantern_app_api_action": 1, "lantern_app_api_poll": 1}


TARGETS = tuple(f"{os}-{isa}" for isa, systems in ac.OSES.items() for os in systems)
CALL_SIZE = {"x86_64": 5, "arm64": 4, "riscv64": 8}

# Each path passes slot+32 and a stack output. Both nonzero status
# and a zero result skip the API_SENT notification.
TRANSFERS = {
    "x86_64": (
        ("498d7c2420 488d742420", "4885c0 0f853f010000 48837c242000 0f8433010000", "bf0d000000 488b7510 48897c2420 4889742428 488d7c2420 488d742430"),
        ("488d7820 488d742420", "4885c0 0f853e020000 48837c242000 0f8432020000", "bf0d000000 4c89fe 48897c2420 4889742428 488d7c2420 488d742430"),
    ),
    "arm64": (
        ("c0820091 e1830191", "600800b5 e93340f9 290800b4", "a00180d2 810a40f9 e00706a9 e0830191 e1c30191"),
        ("00800091 e1830191", "800f00b5 e93340f9 490f00b4", "a00180d2 e10318aa e00706a9 e0830191 e1c30191"),
    ),
    "riscv64": (
        ("13050a02 8a85", "63120510 8262 638f020e", "3545 83350901 2ae0 2ee4 0a85 0c08"),
        ("13050502 8a85", "631d051c 8262 638a021c", "3545 da85 2ae0 2ee4 0a85 0c08"),
    ),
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


def locate(isa, read, caller, extent, name, leaf, needed, publish):
    setup, status, size = map(bytes.fromhex, TRANSFERS[isa][int(name.endswith("_poll"))])
    result = status + size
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
        ac.require(actual == result, f"{name}: unexpected event status or result transfer {actual.hex()}")
        submit = resume + len(result)
        ac.require(submit + CALL_SIZE[isa] <= caller + extent, f"{name}: truncated queue transfer")
        entry, _, _ = signed_call(isa, read, submit, int(isa == "x86_64"))
        ac.require(entry == publish, f"{name}: wrong queue destination {entry:#x}")
        calls.append(dict(caller=name, entry=caller, site=site, resume=resume,
                          queue_site=submit, queue_entry=entry, status_bytes=actual.hex(),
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
                                    name, leaf, needed, linked(PUBLISH)))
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
