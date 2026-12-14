#!/usr/bin/env python3
"""Bind each linked Db part-layout entry and the two direct calls into it."""

import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_db_size_linked import call_target
from check_metrics_observe_linked import mapped_reader
from check_active_validator_indices_link import executable_mappings
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses

FN = "lantern_db_layout"
CALLERS = ("lantern_db_init", "lantern_db_copy")
ARGS = {
    "x86_64": (bytes.fromhex("48 89 df 49 8d 74 24 18"), bytes.fromhex("48 89 ef 49 8d 74 24 18")),
    "arm64": (struct.pack("<II", 0xAA1303E0, 0x910062A1), struct.pack("<II", 0xAA1403E0, 0x910062A1)),
    "riscv64": (bytes.fromhex("26 85 93 85 89 01"), bytes.fromhex("4a 85 93 85 89 01")),
}


@cache
def model_image(isa, os_name, preset):
    _, source, images, relocations, variants = ac.parse_lean_image(ac.lean_image_path(ac.ROOT, isa, FN), isa)
    ac.require(source == "common", "the layout leaf must be in the common image")
    indexes = [i for os, p, f, i in variants if os in (None, os_name) and p == preset and f is None]
    ac.require(len(indexes) == 1 and not relocations[indexes[0]], "expected one self-contained layout image")
    return images[indexes[0]]


@cache
def call_offsets(directory, os_name, isa, preset):
    obj = archive_object(directory, preset, "", "common", os_name, isa)
    result = {}
    layout = obj.functions[FN]
    for caller, arguments in zip(CALLERS, ARGS[isa]):
        info = obj.functions[caller]
        code = ac.chunk(obj.text, info.offset, info.size)
        candidates = [i + len(arguments) for i in range(len(code)) if code[i:].startswith(arguments)]
        ac.require(len(candidates) == 1, f"{caller}: missing or ambiguous argument preparation")
        transfer, = candidates
        result[caller] = (transfer, arguments, layout.offset - info.offset)
    return result


def bind(target, preset, binary, prefixes, nm, bodies=None):
    os_name, isa = target.split("-", 1)
    data = binary.read_bytes()
    reader = mapped_reader(data, tuple(executable_mappings(data, os_name, isa)), binary)
    symbols = symbol_addresses(binary, nm)
    expected = model_image(isa, os_name, preset)
    kind = {"x86_64": "rel32", "arm64": "call", "riscv64": "R_RISCV_CALL"}[isa]
    local = set(symbols.get(FN, ()))

    def entry(name):
        addresses = symbols.get(name, ())
        ac.require(len(addresses) == 1, f"{binary}: expected one {name}")
        return next(iter(addresses))

    ac.require(os_name == "macos" or len(local) == len(prefixes), f"{binary}: expected one local layout entry per profile")
    bindings = []
    for prefix in prefixes:
        profile = "lx" if prefix else "scalar"
        callers = {}
        targets = set()
        for caller, (transfer, arguments, layout_delta) in call_offsets(binary.parent, os_name, isa, preset).items():
            caller_address = entry(prefix + caller)
            call_address = caller_address + transfer
            ac.require(reader(call_address - len(arguments), len(arguments)) == arguments,
                       f"{binary}: {prefix}{caller} moved a different pair of arguments")
            site, resume, destination = call_target(reader, isa, call_address + (isa == "x86_64"), kind)
            # The Mach-O linker omits assembler-local symbols. The relative
            # offset inside the linked object still identifies the same leaf.
            if os_name == "macos":
                ac.require(destination == caller_address + layout_delta,
                           f"{binary}: {prefix}{caller} missed its archive-local layout entry")
            targets.add(destination)
            callers[caller] = dict(site=hex(site), resume=hex(resume), destination=hex(destination),
                                   argument_bytes=arguments.hex())
        ac.require(len(targets) == 1, f"{binary}: the two {profile} callers must share their layout entry")
        address = targets.pop()
        if os_name != "macos":
            ac.require(address in local, f"{binary}: unexpected caller target {address:#x}")
            local.remove(address)
        ac.require(all(int(row["entry"], 16) != address for row in bindings),
                   f"{binary}: mutually distinct profiles must have their own layout entry")
        ac.require(isa == "x86_64" or address % 4 == 0, f"{binary}: misaligned layout entry")
        actual = reader(address, len(expected))
        ac.require(actual == expected, f"{binary}: {prefix}{FN} differs from the modeled instruction bytes")
        label = f"{target}-{preset}-{prefix}{FN}"
        if bodies:
            (bodies / f"{label}.bin").write_bytes(actual)
        bindings.append(dict(profile=profile, body=label, entry=hex(address),
                             size=len(actual), sha256=hashlib.sha256(actual).hexdigest(), callers=callers))
    return dict(binary=str(binary), target=target, preset=preset,
                binary_sha256=hashlib.sha256(data).hexdigest(), bindings=bindings)


def check_target(build, target, nm="llvm-nm", bodies=None, runners=True):
    riscv = target.endswith("-riscv64")
    ext = ".exe" if target.startswith("windows-") else ""
    prefixes = ("",) if riscv else ("", "lx_")
    switches = ("", "-bls-off") if riscv else ("", "-bls-off", "-sha", "-bls-off-sha")
    out = build / target
    for preset in ac.PRESETS:
        application = out / f"lantern-{preset}{ext}"
        yield bind(target, preset, application, prefixes, nm, bodies)
        if runners:
            for fork in ac.FORKS:
                for switch in switches:
                    binary = out / f"runner-{preset}-{fork}{switch}{ext}"
                    row = bind(target, preset, binary, ("",), nm)
                    yield dict(row, fork=fork, runner_switches=switch)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=tuple(f"{os}-{isa}" for isa, oses in ac.OSES.items() for os in oses))
    parser.add_argument("--build", type=Path, default=ac.ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--bodies", type=Path)
    parser.add_argument("--runners", action="store_true")
    args = parser.parse_args()
    if args.bodies:
        args.bodies.mkdir(parents=True, exist_ok=True)
    for row in check_target(args.build, args.target, args.nm, args.bodies, args.runners):
        print(json.dumps(row))


if __name__ == "__main__":
    main()
