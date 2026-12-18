#!/usr/bin/env python3
"""Check all producers, the app bridge and its linked histogram and tables."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
import check_app_met_delay_linked as delay
import check_metrics_observe_linked as histogram
from check_get_seed_linked import function_image, signed_call

NAME = "lantern_app_met_obs"
# Stores of selector and value, histogram address computation and two pointers.
# Each triple follows the local storage used by db_state, step and met_work.
SETUP = {
    "x86_64": (
        "4889b424800000004889942488000000488dbc3b38380000488db42480000000488d942488000000",
        "48897424204889542428488dbc3b38380000488d742420488d542428",
        "48897424304889542438488dbc3b38380000488d742430488d542438"),
    "arm64": (
        "e10b0ca9100787d26902108b2001008be1030391e2230391",
        "e10b06a9100787d26902108b2001008be1830191e2a30191",
        "e10b07a9100787d26902108b2001008be1c30191e2e30191"),
    "riscv64": (
        "aef0b2f4916893888883b382140116958c10b010",
        "2ee032e4916893888883b382140116958a853000",
        "2ee832ec916893888883b382140116950c083008"),
}


def producers(isa, obj, read, anchor, symbols, prefix, bridge):
    sites = []
    for (suffix, count), pattern in zip((("db_state", 1), ("step", 1), ("met_work", 9)), SETUP[isa]):
        name = "lantern_app_" + suffix
        symbol = obj.functions[name]
        address = (next(iter(symbols[name])) if isa == "riscv64" else
                   anchor + symbol.offset - obj.text_labels[prefix + delay.ANCHOR])
        chunk = read(address, symbol.size)
        setup = bytes.fromhex(pattern)
        start = hits = 0
        while (match := chunk.find(setup, start)) >= 0:
            start = match + len(setup)
            pc = address + start
            ac.require(start + delay.CALL_SIZE[isa] <= len(chunk), f"{name}: truncated call")
            dest, _, _ = signed_call(isa, read, pc, int(isa == "x86_64"))
            ac.require(dest == bridge, f"{name}: wrong observation target")
            sites.append(dict(caller=name, pc=pc, destination=dest, setup=pattern,
                              transfer=read(pc, delay.CALL_SIZE[isa]).hex()))
            hits += 1
        ac.require(hits == count, f"{name}: got {hits} observation transfers, expected {count}")
    return sites


def check_target(directory, target, nm="llvm-nm", bodies=False):
    os_name, isa = target.split("-", 1)
    reports = []
    for preset in ac.PRESETS:
        binary = directory / ("lantern-" + preset + (".exe" if os_name == "windows" else ""))
        data = binary.read_bytes()
        read = histogram.mapped_reader(data, list(delay.executable_mappings(data, os_name, isa)), binary)
        symbols = histogram.linked_symbols(binary, nm)
        report = histogram.check(binary, target, preset, directory, nm, None)
        template, relocations = function_image(target, preset, None, NAME)
        for binding in report["bindings"]:
            profile = binding["profile"]
            prefix = "" if profile == "scalar" else "lx_"
            obj = delay.archive_object(directory, preset, prefix, "app", os_name, isa)
            expected, off, kind = histogram.caller_image(directory, preset, prefix, os_name, isa)
            ac.require(template == expected and len(relocations) == 1 and
                       relocations[0] == (off, histogram.LEAF, kind), f"{target}: wrong bridge template")
            bridge = binding["caller"]["entry"]
            callee = binding["entry"]
            size = len(template) + (2 if isa == "riscv64" else 0)
            body = read(bridge, size)
            ac.require(bridge + size <= callee or callee + binding["fetch_size"] <= bridge,
                       f"{binary}: overlapping bodies")
            if isa == "riscv64":
                ac.require(bridge % 4 == 0 and 0x80000000 <= bridge + binding["model_bias"] <=
                           0x100000000 - size, f"{binary}: bad Sail window")
            elif isa == "arm64":
                ac.require(bridge % 4 == 0, f"{binary}: unaligned call")
            else:
                ac.require(bridge + size <= 2**47, f"{binary}: noncanonical call")
            anchor, = symbols[prefix + delay.ANCHOR]
            binding.update(name=NAME, bridge_sha256=hashlib.sha256(body).hexdigest(),
                           calls=producers(isa, obj, read, anchor, symbols, prefix, bridge))
            if bodies:
                stem = directory / f"app-met-obs-{preset}-{profile}"
                table = binding["descriptors"]
                constants = histogram.mapped_reader(data, list(histogram.readonly_mappings(data, os_name)), binary)
                stem.with_suffix(".bin").write_bytes(
                    f"{bridge} {callee} {table} {len(body)} {binding['fetch_size']}\n".encode("ascii") +
                    body + read(callee, binding["fetch_size"]) + constants(table, 912))
        reports.append(report)
    return reports


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--target", required=True, choices=delay.TARGETS)
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--write-bodies", action="store_true")
    args = parser.parse_args()
    for report in check_target(args.directory, args.target, args.nm, args.write_bodies):
        print(json.dumps(report, sort_keys=True))
