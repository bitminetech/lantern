#!/usr/bin/env python3
"""Bind both App line length helpers and all their production calls to executable bytes."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
import check_app_line_to_linked as line_to
from check_active_validator_indices_link import executable_mappings
from check_get_seed_linked import function_image, signed_call
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses

LEAF = "lantern_app_line_clear"
ANCHOR = "lantern_app_main"
START = "lantern_app_line_start"


def callers(isa, function):
    if function == LEAF:
        return {"lantern_app_discv5": 1, "lantern_app_multiaddr": 1}
    ac.require(function == START, f"unknown log length helper {function}")
    counts = dict(api_start=2, boot_nodes=1, builder_conf=1, checkpoint=2, db_custody=1,
                  db_state=1, db_write=1, discv5=1, dv_start=1, engine_conf=3, fail_status=1,
                  log_work=2, loop=2, main=1, met_start=2, net=2, no_memory=1, read=1,
                  start=5, step=1)
    if isa == "arm64":
        del counts["no_memory"]
        counts.update(api_start=3, db_fit=1, dv_start=2, met_start=3, net=3, start=6)
    return {"lantern_app_" + k: v for k, v in counts.items()}


TARGETS = tuple(f"{os}-{isa}" for isa, systems in ac.OSES.items() for os in systems)
CALL_SIZE = {"x86_64": 5, "arm64": 4, "riscv64": 8}

# Form a pointer to the line length at App + 4192. These instructions
# materialize that displacement from rbx, x19 or s1, respectively.
SETUP = {
    "x86_64": "488dbb60100000",
    "arm64": "100c82d2 6002108b",
    "riscv64": "8568 93880806 33851401",
}


def model_bytes(target, preset, function):
    body, relocations = function_image(target, preset, None, function)
    ac.require(not relocations, f"{target}: unexpected {function} relocations")
    return body


def resolve(symbols, name, binary):
    found = symbols.get(name, set())
    ac.require(len(found) == 1, f"{binary}: expected one linked {name} symbol")
    return next(iter(found))


def locate(isa, read, caller, extent, name, leaf, other, copy, needed):
    setup = bytes.fromhex(SETUP[isa])
    raw = read(caller, extent)
    # discv5 calls both helpers with the same argument. Decode the branch
    # following each address calculation before attributing the call.
    # Copying a line to a field also forms this pointer. Check the complete
    # capacity setup and its call target before excluding that use.
    copy_end = None
    if name in line_to.callers(isa):
        call = line_to.locate(isa, read, caller, extent, name, copy, 1)[0]
        args = bytes.fromhex(line_to.SETUP[isa].format(line_to.CAPACITY[isa][int(name.endswith("multiaddr"))]))
        copy_end = call["site"] - len(args) + args.index(setup) + len(setup)
    expected = needed + int(name == "lantern_app_discv5") + int(copy_end is not None)
    ac.require(raw.count(setup) == expected, f"{name}: expected {expected} line length setups")
    calls = []
    offset = 0
    for _ in range(expected):
        offset = raw.index(setup, offset) + len(setup)
        site = caller + offset
        if site == copy_end:
            continue
        resume = site + CALL_SIZE[isa]
        ac.require(resume <= caller + extent, f"{name}: truncated call")
        dest, displacement, _ = signed_call(isa, read, site, int(isa == "x86_64"))
        if dest == other and name == "lantern_app_discv5":
            continue
        ac.require(dest == leaf, f"{name} at {site:#x}: branch to {dest:#x}, expected {leaf:#x}")
        calls.append(dict(caller=name, entry=caller, site=site, resume=resume, line_length_offset=4192,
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
            other = linked(START if function == LEAF else LEAF)
            ac.require(read(leaf, len(body)) == body, f"{app}: linked {profile}{function} differs")
            sites = []
            for name, needed in callers(isa, function).items():
                # The accelerated anchor is exported as lx_lantern_app_main.
                # On COFF its bytes may be included in the preceding symbol.
                if name == ANCHOR:
                    extent = len(obj.text) - obj_anchor
                else:
                    sym = obj.functions[name]
                    extent = min(sym.size, obj_anchor - sym.offset) if sym.offset < obj_anchor else sym.size
                sites.extend(locate(isa, read, linked(name), extent,
                                    name, leaf, other, linked(line_to.LEAF), needed))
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
