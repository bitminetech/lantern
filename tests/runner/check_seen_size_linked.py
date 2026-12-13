#!/usr/bin/env python3
"""Bind Seen sizing bytes, entry placement, and caller transfers in linked products."""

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
from check_db_size_linked import call_target
from check_sha256_short_linked import executable_text, symbol_addresses

FN = "lantern_seen_size"
COMMON_CALLERS = ("lantern_seen_init", "lantern_node_run")
APP_CALLERS = ("lantern_app_start", "lantern_app_grow")
BRANCHES = ((24, 148), (34, 42), (66, 148), (78, 148), (92, 148), (104, 148),
            (112, 148), (124, 148), (134, 148))
JUMP = (40, 34)
SAIL_RAM_START = 0x80000000
SAIL_RAM_END = 0x100000000
LEAN_ISA = {"x86_64": "X86_64", "arm64": "ARM64", "riscv64": "RISCV64"}


def linked_body(data, relocations, isa):
    if isa != "riscv64":
        ac.require(not relocations, "unexpected Seen sizing relocation")
        return data
    expected = sorted([(site, f".local+{dest:#x}", "R_RISCV_BRANCH") for site, dest in BRANCHES] +
                      [(JUMP[0], f".local+{JUMP[1]:#x}", "R_RISCV_RVC_JUMP")])
    ac.require(relocations == expected, "unexpected RISC-V Seen sizing relocations")
    image = bytearray(data)
    for site, target in BRANCHES:
        word, = struct.unpack_from("<I", data, site)
        ac.require(word & 0xFE000F80 == 0 and word & 0x7F == 0x63,
                   f"expected unrelocated B-type instruction at +{site:#x}")
        delta = target - site
        word |= ((delta >> 12 & 1) << 31) | ((delta >> 5 & 63) << 25)
        word |= ((delta >> 1 & 15) << 8) | ((delta >> 11 & 1) << 7)
        struct.pack_into("<I", image, site, word)
    site, target = JUMP
    half, = struct.unpack_from("<H", data, site)
    ac.require(half == 0xA001, "expected unrelocated C.J")
    delta = target - site
    for shift, bits, dest in ((11, 1, 12), (4, 1, 11), (8, 2, 9), (10, 1, 8),
                              (6, 1, 7), (7, 1, 6), (1, 3, 3), (5, 1, 2)):
        half |= ((delta >> shift) & ((1 << bits) - 1)) << dest
    struct.pack_into("<H", image, site, half)
    ac.check_riscv_instruction_boundaries(image)
    return bytes(image)


@cache
def model_bytes(os_name, isa, preset):
    _, source, images, relocs, variants = ac.parse_lean_image(ac.lean_image_path(ac.ROOT, isa, FN), isa)
    ac.require(source == "common", "unexpected Seen sizing object kind")
    indices = [i for os, p, fork, i in variants if os in (None, os_name) and p == preset and fork is None]
    ac.require(len(indices) == 1, f"{os_name}-{isa}/{preset}: missing or ambiguous proof image")
    index, = indices
    return linked_body(images[index], relocs[index], isa)


def archive_object(directory, preset, prefix, member, os_name, isa):
    variant = "-lx" if prefix else ""
    archive = directory / f"liblantern-{preset}{variant}.a"
    data = subprocess.run(["ar", "-p", archive, f"{member}.o"], check=True, capture_output=True).stdout
    return ac.parse_object(data, os_name, isa)


@cache
def caller_sites(directory, preset, prefix, os_name, isa):
    sites = {}
    for member, names in (("common", COMMON_CALLERS), ("app", APP_CALLERS)):
        # The shared parser indexes unprefixed common functions. The linked
        # check below decodes and validates every LX operand at the same site.
        profile = prefix if member == "app" else ""
        obj = archive_object(directory, preset, profile, member, os_name, isa)
        leaf = profile + FN
        for caller in names:
            obj_name = caller
            relocs = [(off, kind) for off, target, kind in ac.normalize_slice(obj, obj_name).relocations
                      if target.removeprefix("_") in (leaf, FN)]
            if (os_name, isa) == ("macos", "arm64") and member == "common" and not relocs:
                # The assembler resolves these same-section transfers before linking.
                sym = obj.functions[obj_name]
                destination = obj.functions.get(leaf, obj.functions.get(FN)).offset
                for off in range(0, sym.size, 4):
                    site = sym.offset + off
                    word, = struct.unpack_from("<I", obj.text, site)
                    if word >> 26 == 0x25 and call_target(
                            lambda addr, length: ac.chunk(obj.text, addr, length),
                            isa, site, "call")[2] == destination:
                        relocs.append((off, "call"))
            ac.require(len(relocs) == 1, f"{directory}/{preset}/{prefix}{caller}: expected one sizing call")
            offset, kind = relocs[0]
            anchor = None
            if os_name == "macos" and member == "app":
                # Xcode omits local code symbols from the final symbol table.
                # The assembly keeps these routines in app_main's text atom.
                start = obj.functions[obj_name].offset
                main = obj.functions["lantern_app_main"].offset
                anchor = (start - main, ac.chunk(obj.text, start, 8))
            sites[caller] = offset, kind, anchor
    return sites


def model_entry(isa, address, size, label):
    """Check the bounds of the corresponding Lean PlacementRange."""
    if isa == "x86_64":
        fits = 0x4000 <= address and address + size <= 2**47
    elif isa == "arm64":
        fits = 0x4000 <= address and address % 4 == 0 and address + size <= 2**64
    else:
        # The linked RV64 image is zero-based. Reserve 256 bytes from the
        # translated entry for the code and the aligned Sail witness data.
        address += SAIL_RAM_START
        fits = SAIL_RAM_START <= address and address % 4 == 0 and address + 256 <= SAIL_RAM_END
    ac.require(fits, f"{label}: entry {address:#x} outside the {isa} admission witness range")
    return address


def write_placement_proof(path, isa, placements):
    proof = f"Lantern.Proofs.{LEAN_ISA[isa]}.{FN}"
    lines = [
        f"import LanternProofs.{LEAN_ISA[isa]}.{FN}.Equal",
        "",
        "-- Resolved linked entries checked by check_seen_size_linked.py.",
        f"open {proof}",
    ]
    for preset, entry, address in sorted(placements):
        lemma = "linkedNonVacuityAt" if isa == "riscv64" else "nonVacuityAt"
        lines.extend((
            "",
            f"example : PlacementWitness .{preset} {address} :=",
            f"  {lemma} .{preset} {entry} (by decide)",
        ))
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def check(directory, target, preset, binary, prefixes, nm, bodies=None, app=False):
    os_name, isa = target.split("-", 1)
    text_base, text = executable_text(binary, os_name, isa)
    symbols = symbol_addresses(binary, nm)
    expected = model_bytes(os_name, isa, preset)

    def read(address, length):
        return ac.chunk(text, address - text_base, length)

    bindings = []
    for prefix in prefixes:
        entries = symbols.get(prefix + FN, ())
        ac.require(len(entries) == 1, f"{binary}: missing or ambiguous {prefix}{FN} entry")
        address, = entries
        actual = read(address, len(expected))
        ac.require(actual == expected, f"{binary}: {prefix}{FN} differs from modeled bytes")
        admitted_entry = model_entry(isa, address, len(actual), f"{binary}: {prefix}{FN}")
        callers = {}
        for caller, (offset, kind, anchor) in caller_sites(directory, preset, prefix, os_name, isa).items():
            if caller in APP_CALLERS and not app:
                continue
            entries = symbols.get(caller if caller in APP_CALLERS else prefix + caller, ())
            if anchor is not None:
                delta, prologue = anchor
                main, = symbols[prefix + "lantern_app_main"]
                entry = main + delta
                ac.require(read(entry, len(prologue)) == prologue,
                           f"{binary}: incorrect placed prologue for {prefix}{caller}")
                entries = (entry,)
            transfers = []
            for entry in entries:
                try:
                    site, resume, destination = call_target(read, isa, entry + offset, kind)
                except ac.ArtifactError:
                    continue
                if destination == address:
                    transfers.append(dict(site=hex(site), resume=hex(resume), destination=hex(destination)))
            ac.require(len(transfers) == 1, f"{binary}: {prefix}{caller} does not uniquely call {prefix}{FN}")
            transfer, = transfers
            if isa == "riscv64":
                site = int(transfer["site"], 16) + SAIL_RAM_START
                resume = int(transfer["resume"], 16) + SAIL_RAM_START
                ac.require(SAIL_RAM_START <= site < resume < SAIL_RAM_END and resume % 2 == 0,
                           f"{binary}: {caller} call or return outside the Sail placement")
            callers[caller] = transfer
        label = f"{target}-{preset}-{prefix}{FN}"
        if bodies:
            (bodies / f"{label}.bin").write_bytes(actual)
        bindings.append(dict(profile="lx" if prefix else "scalar", body=label, entry=hex(address),
                             model_entry=hex(admitted_entry), size=len(actual), sha256=hashlib.sha256(actual).hexdigest(), callers=callers))
    return dict(binary=str(binary), target=target, preset=preset, executable_text_vaddr=hex(text_base),
                binary_sha256=hashlib.sha256(binary.read_bytes()).hexdigest(), bindings=bindings)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=[f"{os}-{isa}" for isa, oses in ac.OSES.items() for os in oses])
    parser.add_argument("--build", type=Path, default=ac.ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--bodies", type=Path)
    parser.add_argument("--placement-proof", type=Path, help="write Lean witnesses for the resolved entries")
    parser.add_argument("--runners", action="store_true", help="also bind ordinary fork runner entries")
    args = parser.parse_args()
    if args.bodies:
        args.bodies.mkdir(parents=True, exist_ok=True)
    _, isa = args.target.split("-", 1)
    riscv = isa == "riscv64"
    extension = ".exe" if args.target.startswith("windows-") else ""
    prefixes = ("",) if riscv else ("", "lx_")
    switches = ("", "-bls-off") if riscv else ("", "-bls-off", "-sha", "-bls-off-sha")
    directory = args.build / args.target
    placements = set()

    def report(row):
        for binding in row["bindings"]:
            placements.add((row["preset"], int(binding["entry"], 16), int(binding["model_entry"], 16)))
        print(json.dumps(row))

    for preset in ac.PRESETS:
        binary = directory / f"lantern-{preset}{extension}"
        report(check(directory, args.target, preset, binary, prefixes, args.nm, args.bodies, app=True))
        if args.runners:
            for fork in ac.FORKS:
                for switch in switches:
                    binary = directory / f"runner-{preset}-{fork}{switch}{extension}"
                    row = check(directory, args.target, preset, binary, ("",), args.nm)
                    report(dict(row, fork=fork, runner_switches=switch))
    if args.placement_proof:
        write_placement_proof(args.placement_proof, isa, placements)


if __name__ == "__main__":
    main()
