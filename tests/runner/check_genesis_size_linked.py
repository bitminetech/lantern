#!/usr/bin/env python3
"""Bind the Phase 0 genesis sizer and its initializer call to linked bytes."""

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

FN = "lantern_initialize_beacon_state_from_eth1_size"
ENTRY = "lantern_phase0_initialize_beacon_state_from_eth1_size"
CALLER = "lantern_phase0_initialize_beacon_state_from_eth1"
# Fixed x86-64 initializer instructions from entry through the final argument setup.
# The frame reserves two additional words for the aligned zero-span call.
# Checking from entry excludes an E8 byte embedded in another instruction.
X86_CALL_PREFIX = bytes.fromhex(
    "53 55 41 54 41 55 41 56 41 57 48 81 ec 88 00 00 00 48 89 fb 48 8b 06 "
    "48 89 44 24 20 48 89 54 24 08 48 8b 01 48 89 04 24 48 89 44 24 58 "
    "4c 89 c5 4d 89 cc 4c 8b ac 24 c0 00 00 00 4c 8b b4 24 c8 00 00 00 "
    "49 8b 45 00 48 89 44 24 10 48 8d 7c 24 58 48 89 ee 48 8d 54 24 28"
)
BRANCH_SITES = (0x2E, 0x3A, 0x46, 0x58, 0x64, 0x76, 0x82, 0x94, 0xA0)


def signed(value, width):
    high = 1 << (width - 1)
    return (value ^ high) - high


def linked_body(image, relocations, isa, preset):
    if isa != "riscv64":
        ac.require(not relocations, "unexpected Phase 0 sizing relocations")
        return image
    shift = 0 if preset == "mainnet" else 2
    sites = [site - shift for site in BRANCH_SITES]
    failure, jump, epilogue = 0xAE - shift, 0xAC - shift, 0xB0 - shift
    expected = [(site, f".local+{failure:#x}", "R_RISCV_BRANCH") for site in sites]
    expected.append((jump, f".local+{epilogue:#x}", "R_RISCV_RVC_JUMP"))
    ac.require(relocations == expected, "unexpected RV64 genesis sizing relocations")
    result = bytearray(image)
    for site in sites:
        word, = struct.unpack_from("<I", image, site)
        displacement = failure - site
        ac.require(word & 0xFE000F80 == 0 and word & 0x7F == 0x63,
                   f"expected unrelocated B-type instruction at +{site:#x}")
        word |= ((displacement >> 12 & 1) << 31) | ((displacement >> 5 & 0x3F) << 25)
        word |= ((displacement >> 1 & 0xF) << 8) | ((displacement >> 11 & 1) << 7)
        struct.pack_into("<I", result, site, word)
    ac.require(struct.unpack_from("<H", image, jump)[0] == 0xA001 and epilogue - jump == 4,
               "expected unrelocated C.J with displacement four")
    struct.pack_into("<H", result, jump, 0xA011)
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
def model_and_caller(build, os_name, isa, preset):
    obj_path = ac.object_path(build, os_name, isa, preset, "fork", "phase0")
    if obj_path.is_file():
        data = obj_path.read_bytes()
    else:
        archive = build / f"{os_name}-{isa}" / f"liblantern-{preset}.a"
        data = subprocess.run(["ar", "-p", archive, "phase0.o"], check=True, capture_output=True).stdout
    obj = ac.parse_object(data, os_name, isa)
    _, _, images, relocs, variants = ac.parse_lean_image(ac.lean_image_path(ac.ROOT, isa, FN), isa)
    matching = [i for os, p, f, i in variants if os in (None, os_name) and p == preset and f == "phase0"]
    ac.require(len(matching) == 1, f"{os_name}-{isa}/{preset}: missing or ambiguous proof image")
    index = matching[0]
    expected = linked_body(images[index], relocs[index], isa, preset)
    if isa == "riscv64":
        ac.check_riscv_instruction_boundaries(expected)
    call_sites = [(site, kind) for site, fn, kind in ac.normalize_slice(obj, CALLER).relocations
                  if fn.removeprefix("_") in (FN, ENTRY)]
    if not call_sites and isa in ("x86_64", "arm64"):
        callee = obj.functions[ENTRY].offset
        caller = obj.functions[CALLER]
        if isa == "x86_64":
            site = caller.offset + len(X86_CALL_PREFIX)
            if obj.text[caller.offset:site] == X86_CALL_PREFIX and (
                obj.text[site] == 0xE8 and site + 5 + struct.unpack_from("<i", obj.text, site + 1)[0] == callee
            ):
                call_sites.append((len(X86_CALL_PREFIX) + 1, "rel32"))
        else:
            for offset in range(0, caller.size, 4):
                site = caller.offset + offset
                word, = struct.unpack_from("<I", obj.text, site)
                if word >> 26 == 0x25 and site + signed(word & 0x3FFFFFF, 26) * 4 == callee:
                    call_sites.append((offset, "call"))
    ac.require(len(call_sites) == 1, f"{obj_path}: expected one Phase 0 sizing transfer")
    if isa == "x86_64":
        ac.require(call_sites[0] == (len(X86_CALL_PREFIX) + 1, "rel32"),
                   f"{obj_path}: x86-64 sizing call has an unexpected instruction boundary")
    return expected, call_sites[0]


def check(build, target, preset, binary, prefixes, nm, bodies=None):
    os_name, isa = target.split("-", 1)
    text_base, text = executable_text(binary, os_name, isa)
    symbols = symbol_addresses(binary, nm)
    expected, call_site = model_and_caller(build, os_name, isa, preset)

    def read(address, length):
        return ac.chunk(text, address - text_base, length)

    def entry(name):
        addresses = symbols.get(name, ())
        ac.require(len(addresses) == 1, f"{binary}: expected one {name} entry")
        return next(iter(addresses))

    bindings = []
    for prefix in prefixes:
        address = entry(prefix + ENTRY)
        fetch_size = (len(expected) + 3) & ~3 if isa == "riscv64" else len(expected)
        fetch = read(address, fetch_size)
        actual = fetch[:len(expected)]
        ac.require(actual == expected, f"{binary}: {prefix}{ENTRY} differs from modeled bytes")
        ac.require(isa == "x86_64" or address % 4 == 0, f"{binary}: misaligned {prefix}{ENTRY}")
        offset, kind = call_site
        caller_entry = entry(prefix + CALLER)
        if isa == "x86_64":
            ac.require(read(caller_entry, len(X86_CALL_PREFIX)) == X86_CALL_PREFIX,
                       f"{binary}: {prefix}{CALLER} prefix before sizing call differs")
        site, resume, destination = call_target(read, isa, caller_entry + offset, kind)
        ac.require(destination == address, f"{binary}: {prefix}{CALLER} resolves to {destination:#x}")
        caller = dict(site=hex(site), resume=hex(resume), destination=hex(destination))
        label = f"{target}-{preset}-{prefix}{ENTRY}"
        if bodies:
            (bodies / f"{label}.bin").write_bytes(fetch)
        bindings.append(dict(profile="lx" if prefix else "scalar", body=label, entry=hex(address),
                             size=len(actual), sha256=hashlib.sha256(actual).hexdigest(),
                             fetch_size=len(fetch), fetch_sha256=hashlib.sha256(fetch).hexdigest(),
                             caller=caller))
    return dict(binary=str(binary), target=target, preset=preset, executable_text_vaddr=hex(text_base),
                binary_sha256=hashlib.sha256(binary.read_bytes()).hexdigest(), bindings=bindings)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=[f"{os}-{isa}" for isa, oses in ac.OSES.items() for os in oses])
    parser.add_argument("--build", type=Path, default=ac.ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--bodies", type=Path)
    parser.add_argument("--runners", action="store_true", help="also audit every Phase 0 runner")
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
            for switch in switches:
                binary = directory / f"runner-{preset}-phase0{switch}{extension}"
                row = check(args.build, args.target, preset, binary, ("",), args.nm)
                print(json.dumps(dict(row, fork="phase0", runner_switches=switch)))


if __name__ == "__main__":
    main()
