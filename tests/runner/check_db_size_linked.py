#!/usr/bin/env python3
"""Check the sizing leaf and its two direct callers in every linked target profile."""

import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_sha256_short_linked import executable_text, symbol_addresses

FN = "lantern_db_size"
CALLERS = ("lantern_db_init", "lantern_db_copy")
BRANCH_SITES = (4, 16, 24, 44, 56, 64)
FAILURE = 76


def signed(value, width):
    high = 1 << (width - 1)
    return (value ^ high) - high


def linked_body(image, relocations, isa):
    if isa != "riscv64":
        ac.require(not relocations, "unexpected database-size relocations")
        return image
    ac.require(relocations == [(site, ".local+0x4c", "R_RISCV_BRANCH") for site in BRANCH_SITES],
               "unexpected RV64 sizing branch relocations")
    result = bytearray(image)
    for site in BRANCH_SITES:
        word, = struct.unpack_from("<I", image, site)
        displacement = FAILURE - site
        ac.require(word & 0xFE000F80 == 0 and word & 0x7F == 0x63,
                   f"expected unrelocated B-type instruction at +{site:#x}")
        word |= ((displacement >> 12 & 1) << 31) | ((displacement >> 5 & 0x3F) << 25)
        word |= ((displacement >> 1 & 0xF) << 8) | ((displacement >> 11 & 1) << 7)
        struct.pack_into("<I", result, site, word)
    return bytes(result)


def call_target(read, isa, site, kind):
    if isa == "x86_64":
        ac.require(kind == "rel32" and read(site - 1, 1) == b"\xe8", "expected CALL rel32")
        displacement, = struct.unpack("<i", read(site, 4))
        return site - 1, site + 4, site + 4 + displacement
    if isa == "arm64":
        word, = struct.unpack("<I", read(site, 4))
        ac.require(kind == "call" and word >> 26 == 0x25, "expected BL")
        return site, site + 4, site + signed(word & 0x3FFFFFF, 26) * 4
    upper, lower = struct.unpack("<II", read(site, 8))
    ac.require(kind in ("R_RISCV_CALL", "R_RISCV_CALL_PLT") and upper & 0xFFF == 0x097
               and lower & 0xFFFFF == 0x080E7, "expected AUIPC/JALR with ra")
    return site, site + 8, (site + signed(upper & 0xFFFFF000, 32) + signed(lower >> 20, 12)) & ~1


@cache
def model_and_callers(build, os_name, isa, preset):
    obj_path = ac.object_path(build, os_name, isa, preset, "common", None)
    if obj_path.is_file():
        data = obj_path.read_bytes()
    else:
        archive = build / f"{os_name}-{isa}" / f"liblantern-{preset}.a"
        data = subprocess.run(["ar", "-p", archive, "common.o"], check=True, capture_output=True).stdout
    obj = ac.parse_object(data, os_name, isa)
    _, _, images, relocs, variants = ac.parse_lean_image(ac.lean_image_path(ac.ROOT, isa, FN), isa)
    matching = [index for os, p, f, index in variants if os in (None, os_name) and p == preset and f is None]
    ac.require(len(matching) == 1, f"{os_name}-{isa}/{preset}: missing or ambiguous proof image")
    index = matching[0]
    expected = linked_body(images[index], relocs[index], isa)
    if isa == "riscv64":
        ac.check_riscv_instruction_boundaries(expected)
    call_sites = {}
    for caller in CALLERS:
        relocations = [(site, kind) for site, callee, kind in ac.normalize_slice(obj, caller).relocations
                       if callee.removeprefix("_") == FN]
        if (os_name, isa) == ("macos", "arm64") and not relocations:
            # The Mach-O assembler resolves these same-section branches itself.
            caller_info = obj.functions[caller]
            leaf_offset = obj.functions[FN].offset
            for site in range(0, caller_info.size, 4):
                address = caller_info.offset + site
                word, = struct.unpack_from("<I", obj.text, address)
                if word >> 26 == 0x25 and address + signed(word & 0x3FFFFFF, 26) * 4 == leaf_offset:
                    relocations.append((site, "call"))
        ac.require(len(relocations) == 1, f"{obj_path}: expected one sizing transfer in {caller}")
        call_sites[caller] = relocations[0]
    return expected, call_sites


def check(build, target, preset, binary, prefixes, nm, bodies=None):
    os_name, isa = target.split("-", 1)
    text_base, text = executable_text(binary, os_name, isa)
    symbols = symbol_addresses(binary, nm)
    expected, call_sites = model_and_callers(build, os_name, isa, preset)

    def read(address, length):
        return ac.chunk(text, address - text_base, length)

    def entry(name):
        addresses = symbols.get(name, ())
        ac.require(len(addresses) == 1, f"{binary}: expected one {name} entry")
        return next(iter(addresses))

    bindings = []
    for prefix in prefixes:
        address = entry(prefix + FN)
        actual = read(address, len(expected))
        ac.require(actual == expected, f"{binary}: {prefix}{FN} differs from modeled bytes")
        ac.require(isa == "x86_64" or address % 4 == 0, f"{binary}: misaligned {prefix}{FN}")
        callers = {}
        for caller, (offset, kind) in call_sites.items():
            site, resume, destination = call_target(read, isa, entry(prefix + caller) + offset, kind)
            ac.require(destination == address, f"{binary}: {prefix}{caller} resolves to {destination:#x}")
            callers[caller] = dict(site=hex(site), resume=hex(resume), destination=hex(destination))
        label = f"{target}-{preset}-{prefix}{FN}"
        if bodies:
            (bodies / f"{label}.bin").write_bytes(actual)
        bindings.append(dict(profile="lx" if prefix else "scalar", body=label, entry=hex(address),
                             size=len(actual), sha256=hashlib.sha256(actual).hexdigest(), callers=callers))
    return dict(binary=str(binary), target=target, preset=preset, executable_text_vaddr=hex(text_base),
                binary_sha256=hashlib.sha256(binary.read_bytes()).hexdigest(), bindings=bindings)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=[f"{os}-{isa}" for isa, oses in ac.OSES.items() for os in oses])
    parser.add_argument("--build", type=Path, default=ac.ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--bodies", type=Path)
    parser.add_argument("--runners", action="store_true", help="also audit every ordinary fork runner")
    args = parser.parse_args()
    if args.bodies:
        args.bodies.mkdir(parents=True, exist_ok=True)
    riscv = args.target.endswith("-riscv64")
    extension = ".exe" if args.target.startswith("windows-") else ""
    prefixes = ("",) if riscv else ("", "lx_")
    switches = ("", "-bls-off") if riscv else ("", "-bls-off", "-sha", "-bls-off-sha")
    directory = args.build / args.target
    for preset in ac.PRESETS:
        binary = directory / f"lantern-{preset}{extension}"
        print(json.dumps(check(args.build, args.target, preset, binary, prefixes, args.nm, args.bodies)))
        if args.runners:
            for fork in ac.FORKS:
                for switch in switches:
                    binary = directory / f"runner-{preset}-{fork}{switch}{extension}"
                    row = check(args.build, args.target, preset, binary, ("",), args.nm)
                    print(json.dumps(dict(row, fork=fork, runner_switches=switch)))


if __name__ == "__main__":
    main()
