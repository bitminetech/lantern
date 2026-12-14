#!/usr/bin/env python3
"""Bind both pending kind calls and their pointer arguments in linked products."""

import argparse
from functools import cache
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_active_validator_indices_link import executable_mappings, uint8s
from check_get_seed_linked import profiles, signed_call
from check_node_pending_linked import CALLERS, MODULE, bind, link_local_branches
from check_seen_size_linked import archive_object


FUNCTION = "lantern_api_pending_kind"

# In order, address NodeApi.op and the existing per-caller stack kind slot.
# x86_64 includes the CALL opcode because the relocation points at its immediate.
ARGUMENTS = {
    "x86_64": ("488d7b08488d742418e8", "488d7b08488d742470e8"),
    "arm64": ("c0220091e1c30091", "c0220091e1830291"),
    "riscv64": ("13058a002c08", "13058a00ac00"),
}


# The first unsigned test accepts op - 14 <= 2. The second test skips the
# pending arm when op - 78 > 1. Displacements are part of the guarded path.
JSON_GUARDS = {
    "x86_64": "488b43084883e80e4883f802760e488b43084883e84e4883f801770a",
    "arm64": "2a3900d15f0900f1890000542a3901d15f0500f188000054",
    "riscv64": "83328a00138322ff894363f76300138322fb854363e96300",
}
CHUNK_GUARDS = {
    "x86_64": ("4989c04983e80e4983f802760d4989c04983e84e4983f801770e", 11),
    "arm64": ("2b3900d17f0900f1890000542b3901d17f0500f188000054", 8),
    "riscv64": ("138322ff894363f76300138322fb854363e76300", 6),
}


@cache
def model(isa, os_name, preset):
    _, _, images, relocations, variants = ac.parse_lean_image(
        ac.lean_image_path(ac.ROOT, isa, FUNCTION), isa
    )
    indices = [i for os, p, f, i in variants if os in (None, os_name) and p == preset and f is None]
    ac.require(len(indices) == 1, f"{os_name}-{isa}/{preset}: ambiguous {FUNCTION} image")
    index, = indices
    expected_relocations = [(6, ".local+0x1a", "R_RISCV_BRANCH"),
                            (18, ".local+0x1a", "R_RISCV_BRANCH")] if isa == "riscv64" else []
    ac.require(relocations[index] == expected_relocations, f"{FUNCTION}: unexpected branch relocations")
    return link_local_branches(images[index], relocations[index])


@cache
def caller_sites(directory, target, preset, prefix):
    os_name, isa = target.split("-", 1)
    obj = archive_object(directory, preset, prefix, "common", os_name, isa)
    target_offset = obj.functions[FUNCTION].offset

    def read(address, length):
        return ac.chunk(obj.text, address, length)

    calls = []
    for caller, encoded in zip(CALLERS, ARGUMENTS[isa], strict=True):
        setup = bytes.fromhex(encoded)
        section = ac.normalize_slice(obj, caller)
        start = section.bytes.find(setup)
        ac.require(start >= 0 and section.bytes.find(setup, start + 1) < 0,
                   f"{target}/{preset}/{prefix}{caller}: ambiguous pointer setup")
        site = start + len(setup)
        transfers = [offset for offset, name, _ in section.relocations
                     if name.removeprefix("_") == FUNCTION]
        if transfers:
            ac.require(transfers == [site], f"{caller}: call relocation misses pointer setup")
        else:
            destination, _, _ = signed_call(isa, read, obj.functions[caller].offset, site)
            ac.require(destination == target_offset, f"{caller}: wrong same-section call")
        guard_offset = None
        if caller == CALLERS[1]:
            encoded_guard, anchor_size = CHUNK_GUARDS[isa]
            anchor = bytes.fromhex(encoded_guard)[:anchor_size]
            guard_offset = section.bytes.find(anchor)
            ac.require(0 <= guard_offset < start and section.bytes.find(anchor, guard_offset + 1) < 0,
                       f"{target}/{preset}/{prefix}{caller}: ambiguous pending stream guard")
        calls.append((caller, site, setup, guard_offset))
    return calls


def check(path, target, preset, directory, nm, accelerated):
    os_name, isa = target.split("-", 1)
    expected = model(isa, os_name, preset)
    report, _ = bind(path, target, preset, directory, nm, accelerated)
    data = path.read_bytes()
    mappings = list(executable_mappings(data, os_name, isa))

    def read(address, length):
        offsets = [address - start + offset for start, size, offset in mappings
                   if start <= address and address + length <= start + size]
        ac.require(len(offsets) == 1, f"{path}: invalid executable extent at {address:#x}")
        return ac.chunk(data, offsets[0], length)

    guard = bytes.fromhex(JSON_GUARDS[isa])
    json_gates = {}
    for start, size, offset in mappings:
        index = data.find(guard, offset, offset + size)
        while index >= 0:
            gate = start + index - offset
            call = len(guard) + (1 if isa == "x86_64" else 0)
            destination, _, _ = signed_call(isa, read, gate, call)
            json_gates.setdefault(destination, []).append(gate)
            index = data.find(guard, index + 1, offset + size)

    origins = {caller: list(dict.fromkeys(b["caller"] for b in report["bindings"]
                                          if b["caller_name"] == caller)) for caller in CALLERS}
    variants = ("", "lx_") if isa != "riscv64" and path.name.startswith("lantern-") else ("",)
    records, claims = [], []
    for i, prefix in enumerate(variants):
        leaves = set()
        for caller, offset, setup, guard_offset in caller_sites(directory, target, preset, prefix):
            ac.require(len(origins[caller]) == len(variants), f"{path}: ambiguous linked caller {caller}")
            origin = origins[caller][i]
            site = origin + offset
            ac.require(read(site - len(setup), len(setup)) == setup, f"{path}: linked {caller} pointer setup differs")
            leaf, displacement, operand = signed_call(isa, read, origin, offset)
            body = read(leaf, len(expected))
            ac.require(body == expected, f"{path}: {caller} calls a body that differs from the proof image")
            leaves.add(leaf)
            record = dict(caller=caller, address=origin, call=site, leaf=leaf, arguments=setup.hex(),
                          displacement=displacement, operand=operand.hex(), body=body.hex())
            if guard_offset is None:
                gates = json_gates.get(origin, ())
                ac.require(len(gates) == 1, f"{path}: {caller} lacks a unique guarded entry")
                record.update(guard=gates[0], guard_bytes=guard.hex())
            else:
                gate = origin + guard_offset
                encoded, _ = CHUNK_GUARDS[isa]
                ac.require(read(gate, len(bytes.fromhex(encoded))).hex() == encoded,
                           f"{path}: unexpected pending stream guard at {gate:#x}")
                record.update(guard=gate, guard_bytes=encoded)
            packed = int.from_bytes(operand, "little")
            byte_list = uint8s(body)
            if isa == "x86_64":
                ac.require(0 <= leaf < leaf + len(body) <= 2**47, f"{path}: noncanonical leaf")
                formula = f"(({packed}#32 : BitVec 32).toInt)"
                pc = site + 4
                claims.append(f"example : {leaf} + {len(body)} ≤ 2^47 := by decide")
                claims.append(f"example : bytes0.data.toList = {byte_list} := by decide")
            elif isa == "arm64":
                ac.require(leaf % 4 == 0, f"{path}: unaligned leaf")
                claims.append(f"example : {leaf} % 4 = 0 := by decide")
                formula = f"(4 * (({packed}#32 : BitVec 32).setWidth 26).toInt)"
                pc = site
                claims.append(f"example : bytes0.data.toList = {byte_list} := by decide")
            else:
                bias = 0 if leaf >= 0x80000000 else 0x80000000
                ac.require(leaf % 4 == 0 and site + displacement == leaf and
                           0x80000000 <= leaf + bias < leaf + bias + len(body) <= 0x100000000,
                           f"{path}: cannot place leaf and signed call in Sail RAM")
                formula = (f"(4096 * (({packed & 0xffffffff}#32 : BitVec 32).extractLsb' 12 20).toInt"
                           f" + (({packed >> 32}#32 : BitVec 32).extractLsb' 20 12).toInt)")
                pc = site
                record.update(sail_base=leaf + bias, fetch_bytes=len(body), bias=bias)
                claims.extend((f"example : linkedImage.data.toList = {byte_list} := by decide",
                               f"example : ({pc + bias} : Int) + {formula} = {leaf + bias} := by decide",
                               f"example : PlacementWitness .{preset} {leaf + bias} :="
                               f" nonVacuityAt .{preset} {leaf + bias} (by decide)"))
            claims.append(f"example : ({pc} : Int) + {formula} = {leaf} := by decide")
            records.append(dict(prefix=prefix, **record))
        ac.require(len(leaves) == 1, f"{path}: callers disagree on the {prefix} leaf")
    report["bindings"] = records
    return report, claims


def check_target(directory, target, nm="llvm-nm"):
    reports, claims = [], []
    for path, preset, accelerated in profiles(directory, target):
        report, checked = check(path, target, preset, directory, nm, accelerated)
        reports.append(report)
        claims.extend(checked)
    return reports, claims


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--target", required=True)
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--report", type=Path)
    parser.add_argument("--lean", type=Path)
    parser.add_argument("--bodies", type=Path)
    args = parser.parse_args()
    _, isa = args.target.split("-", 1)
    reports, claims = check_target(args.directory, args.target, args.nm)
    if args.bodies:
        args.bodies.mkdir(parents=True, exist_ok=True)
        for preset in ac.PRESETS:
            for prefix in (("",) if isa == "riscv64" else ("", "lx_")):
                values = {b["body"] for r in reports if r["preset"] == preset for b in r["bindings"]
                          if b["prefix"] == prefix}
                ac.require(len(values) == 1, f"{args.target}/{preset}/{prefix}: inconsistent linked leaves")
                body, = values
                suffix = "-lx" if prefix else ""
                (args.bodies / f"api-pending-kind-{preset}{suffix}.bin").write_bytes(bytes.fromhex(body))
    if args.report:
        args.report.write_text(json.dumps(reports, indent=2) + "\n", encoding="utf-8")
    if args.lean:
        module = MODULE[isa]
        model_module = f"LanternModels.{module}.{FUNCTION}Image"
        proof_module = f"LanternProofs.{module}.{FUNCTION}.Placement"
        imported = proof_module if isa == "riscv64" else model_module
        namespace = (("Lantern.Proofs" if isa == "riscv64" else "Lantern.Models")
                     + f".{module}.{FUNCTION}")
        args.lean.write_text(f"import {imported}\nopen {namespace}\n\n"
                             + "\n".join(dict.fromkeys(claims)) + "\n", encoding="utf-8")
    print(f"{args.target}: {sum(len(r['bindings']) for r in reports)} linked pending kind calls in {len(reports)} products")


if __name__ == "__main__":
    main()
