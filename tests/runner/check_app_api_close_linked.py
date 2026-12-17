#!/usr/bin/env python3
"""Bind the close action and all production calls to executable bytes."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
import check_app_connection_slot_linked as slots
import check_app_api_room_linked as room
from check_node_store_slot_linked import decoded_calls
from check_active_validator_indices_link import executable_mappings
from check_get_seed_linked import function_image, signed_call
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses


LEAF = "lantern_app_api_close"
ANCHOR = "lantern_app_main"
FLUSH = "lantern_app_api_flush"


def callers(isa):
    return {"lantern_app_api_action": 2, "lantern_app_api_poll": 3}


TARGETS = tuple(f"{os}-{isa}" for isa, systems in ac.OSES.items() for os in systems)
CALL_SIZE = {"x86_64": 5, "arm64": 4, "riscv64": 8}

# From a successful generation lookup, save the slot mode pointer, then
# reserve one CLOSE action. A miss or a full buffer skips the close.
HANDOFF = {
    "x86_64": ("48897c2420", "0f848a000000 480383200b0000 488d4008 4889442428",
               "4889c2 488b742428 488d7c2420"),
    "arm64": ("e03300f9", "00040054 699245f9 2001008b 00200091 e03700f9",
              "e20300aa e13740f9 e0830191"),
    "riscv64": ("2ae0", "630e5506 8568 938808b2 a698 83b20800 1695 2105 2ae4",
                "2a86 a265 0a85"),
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


def locate(isa, read, caller, extent, name, leaf, needed, linked, preset):
    calls = slots.locate(isa, read, caller, extent, name, linked(slots.API),
                         slots.API, slots.callers(slots.API)[name])
    reservations = room.locate(isa, read, caller, extent, name, linked(room.LEAF),
                               room.callers(isa)[name], linked(FLUSH), preset)
    pairs = ((1, 0), (2, 2)) if name.endswith("_action") else ((1, 2), (3, 3), (4, 4))
    sites = [bind_close(isa, read, caller, extent, name, leaf, calls[i], reservations[j])
             for i, j in pairs]
    ac.require(len(sites) == needed and decoded_calls(isa, read(caller, extent), caller, leaf) ==
               [item["site"] - caller for item in sites], f"{name}: incomplete close coverage")
    return sites


def bind_close(isa, read, caller, extent, name, leaf, lookup, reserve):
    save, mode, args = (bytes.fromhex(x) for x in HANDOFF[isa])
    setup, reload_word = slots.wrapper(isa, name, slots.API, close=True)
    start = lookup["site"] - len(setup) - len(save)
    ac.require(start >= caller and read(start, len(save)) == save, f"{name}: missing connection save")
    inputs, _, commit = room.BUFFERS[isa][0]
    between = mode + bytes.fromhex(room.TRANSFERS[isa][0][0] + " " + inputs)
    pos = lookup["resume"] + len(reload_word)
    ac.require(pos + len(between) == reserve["site"] and read(pos, len(between)) == between,
               f"{name}: bad mode or room transfer")
    pos = reserve["flush_site"] + CALL_SIZE[isa] + len(bytes.fromhex(commit))
    site = pos + len(args)
    resume = site + CALL_SIZE[isa]
    ac.require(resume <= caller + extent and read(pos, len(args)) == args, f"{name}: bad close arguments")
    dest, displacement, _ = signed_call(isa, read, site, int(isa == "x86_64"))
    ac.require(dest == leaf,
               f"{name}: incomplete close coverage")
    return dict(caller=name, entry=caller, site=site, resume=resume, lookup=lookup, reservation=reserve,
                 call_bytes=read(site, CALL_SIZE[isa]).hex(), displacement=displacement)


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
                                    name, leaf, needed, linked, preset))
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
