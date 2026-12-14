#!/usr/bin/env python3
"""Check the Node sizing bytes and their production caller transfers after linking."""

import argparse
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_db_size_linked import call_target
from check_seen_size_linked import archive_object
from check_sha256_short_linked import executable_text, symbol_addresses

FN = "lantern_node_size"
COMMON_CALLERS = ("lantern_node_init", "lantern_node_copy")
APP_CALLERS = ("lantern_app_start", "lantern_app_grow")
RAM = 0x80000000
RV_FIXTURE_EXTENT = 768
RV_FAILURE = 0x21A
LEAN_ISA = {"x86_64": "X86_64", "arm64": "ARM64", "riscv64": "RISCV64"}


def linked_body(data, relocations, isa):
    if isa != "riscv64":
        ac.require(not relocations, f"unexpected {isa} Node sizing relocations")
        return data

    image = bytearray(data)
    branches = []
    offset = 0
    ac.check_riscv_instruction_boundaries(data)
    while offset < len(data):
        opcode = data[offset] & 0x7F
        width = 4 if opcode & 3 == 3 else 2
        if width == 4 and opcode == 0x63:
            branches.append(offset)
        offset += width

    expected = [(site, f".local+{RV_FAILURE:#x}", "R_RISCV_BRANCH") for site in branches]
    ac.require(relocations == expected, "unexpected RV64 Node sizing relocation or target")
    for site in branches:
        delta = RV_FAILURE - site
        word, = struct.unpack_from("<I", data, site)
        ac.require(word & 0xFE000F80 == 0 and 0 < delta < 4096 and delta % 2 == 0,
                   f"unexpected RV64 branch immediate at +{site:#x}")
        word |= ((delta >> 12 & 1) << 31) | ((delta >> 5 & 63) << 25)
        word |= ((delta >> 1 & 15) << 8) | ((delta >> 11 & 1) << 7)
        struct.pack_into("<I", image, site, word)
    return bytes(image)


@lru_cache(None)
def model_bytes(os_name, isa, preset):
    _, source, images, relocs, variants = ac.parse_lean_image(ac.lean_image_path(ac.ROOT, isa, FN), isa)
    ac.require(source == "common", "unexpected Node sizing object kind")
    indices = [i for os, p, fork, i in variants if os in (None, os_name) and p == preset and fork is None]
    ac.require(len(indices) == 1, f"{os_name}-{isa}/{preset}: missing or ambiguous proof image")
    index, = indices
    return linked_body(images[index], relocs[index], isa)


@lru_cache(None)
def caller_sites(directory, preset, prefix, os_name, isa, app):
    sites = {}
    groups = [("common", COMMON_CALLERS)]
    if app:
        groups.append(("app", APP_CALLERS))
    for member, names in groups:
        # Common code is in both archives. Objcopy preserves the layout.
        profile = prefix if member == "app" else ""
        obj = archive_object(directory, preset, profile, member, os_name, isa)
        for caller in names:
            relocs = [(off, kind) for off, target, kind in ac.normalize_slice(obj, caller).relocations
                      if target.removeprefix("_") in (FN, profile + FN)]
            if (os_name, isa, member) == ("macos", "arm64", "common") and not relocs:
                # The assembler can resolve calls within the common text section.
                sym = obj.functions[caller]
                destination = obj.functions[FN].offset

                def read(address, length):
                    return ac.chunk(obj.text, address, length)

                for off in range(0, sym.size, 4):
                    site = sym.offset + off
                    word, = struct.unpack("<I", read(site, 4))
                    if word >> 26 == 0x25 and call_target(read, isa, site, "call")[2] == destination:
                        relocs.append((off, "call"))
            ac.require(len(relocs) == 1, f"{directory}/{preset}/{prefix}{caller}: expected one sizing call")
            offset, kind = relocs[0]
            anchor = None
            if os_name == "macos" and member == "app":
                # Local app symbols are in the linked app_main text atom on Mach-O.
                start = obj.functions[caller].offset
                main = obj.functions["lantern_app_main"].offset
                anchor = (start - main, ac.chunk(obj.text, start, 8))
            sites[caller] = offset, kind, anchor
    return sites


def model_entry(isa, address, size, label):
    if isa == "x86_64":
        fits = 0x4000 <= address and address + size <= 2**47
    elif isa == "arm64":
        fits = 0x4000 <= address and address % 4 == 0 and address + size <= 2**64
    else:
        # Translate static ELF addresses into the modeled Sail RAM window.
        address += RAM
        fits = RAM <= address and address % 4 == 0 and address + RV_FIXTURE_EXTENT <= 2 * RAM
    ac.require(fits, f"{label}: entry {address:#x} outside the {isa} placement range")
    return address


def write_placement_proof(path, isa, placements):
    proof = f"Lantern.Proofs.{LEAN_ISA[isa]}.{FN}"
    lines = [f"import {proof.replace('Lantern.Proofs', 'LanternProofs')}.Placement", "", f"open {proof}"]
    for preset, linked, modeled in sorted(placements):
        lemma = "linkedNonVacuityAt" if isa == "riscv64" else "nonVacuityAt"
        lines += ["", f"example : PlacementWitness .{preset} {modeled} :=",
                  f"  {lemma} .{preset} {linked} (by decide)"]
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
        # Sail fetches four bytes at the last compressed return.
        # Both trailing bytes must be in linked text and may hold any value.
        extent = len(expected) + (2 if isa == "riscv64" else 0)
        actual = read(address, extent)[:len(expected)]
        ac.require(actual == expected, f"{binary}: {prefix}{FN} differs from modeled bytes")
        admitted = model_entry(isa, address, len(actual), f"{binary}: {prefix}{FN}")
        callers = {}
        for caller, (offset, kind, anchor) in caller_sites(directory, preset, prefix, os_name, isa, app).items():
            entries = symbols.get(caller if caller in APP_CALLERS else prefix + caller, ())
            if anchor is not None:
                delta, prologue = anchor
                main, = symbols[prefix + "lantern_app_main"]
                entry = main + delta
                ac.require(read(entry, len(prologue)) == prologue,
                           f"{binary}: unexpected prologue for {prefix}{caller}")
                entries = (entry,)
            transfers = []
            for entry in entries:
                try:
                    site, resume, destination = call_target(read, isa, entry + offset, kind)
                except ac.ArtifactError:
                    continue
                if destination == address:
                    if isa == "riscv64":
                        ac.require(0 <= site < resume < RAM and resume % 2 == 0,
                                   f"{binary}: {caller} call or return outside modeled Sail RAM")
                    transfers.append(dict(site=hex(site), resume=hex(resume), destination=hex(destination)))
            ac.require(len(transfers) == 1, f"{binary}: {prefix}{caller} does not uniquely call {prefix}{FN}")
            callers[caller], = transfers
        label = f"{target}-{preset}-{prefix}{FN}"
        if bodies:
            (bodies / f"{label}.bin").write_bytes(actual)
        bindings.append(dict(profile="lx" if prefix else "scalar", body=label, entry=hex(address),
                             model_entry=hex(admitted), size=len(actual), sha256=hashlib.sha256(actual).hexdigest(),
                             callers=callers))
    return dict(binary=str(binary), target=target, preset=preset, executable_text_vaddr=hex(text_base),
                binary_sha256=hashlib.sha256(binary.read_bytes()).hexdigest(), bindings=bindings)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=[f"{os}-{isa}" for isa, oses in ac.OSES.items() for os in oses])
    parser.add_argument("--build", type=Path, default=ac.ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--bodies", type=Path)
    parser.add_argument("--placement-proof", type=Path, help="write Lean witnesses for the linked entries")
    parser.add_argument("--runners", action="store_true", help="also bind each ordinary fork runner")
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
