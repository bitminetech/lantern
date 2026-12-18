#!/usr/bin/env python3
"""Bind the on_tick and its fork dispatch to linked executable bytes."""

import argparse
import hashlib
import json
from pathlib import Path
from functools import cache
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_active_validator_indices_link import executable_mappings
from check_committee_cache_init_linked import validate_dispatch
from check_committee_cache_size_linked import resume_target, riscv_b_displacement, signed
from check_get_seed_linked import function_image, profiles, signed_call
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses

FUNCTION = "lantern_on_tick"
CALLER = "lantern_node_event"
from check_sha256_at_linked import patch_local
from check_node_store_slot_linked import TARGETS

COMPARE_BYTES = {"x86_64": 6, "arm64": 8, "riscv64": 6}
CALL_SIZE = {"x86_64": 5, "arm64": 4, "riscv64": 8}
ARGUMENTS = {
    "x86_64": bytes.fromhex("4989c2 4889ef 498d742410 488d542440"),
    "arm64": bytes.fromhex("ef0300aa e00314aa a1420091 e2030291"),
    "riscv64": bytes.fromhex("aa8f 4a85 93850901 1010"),
}


def check_return(read, isa, pc):
    if isa == "x86_64":
        ac.require(read(pc, 5) == bytes.fromhex("4885c00f85"), "missing status guard")
        success = pc + 9
        failure = success + int.from_bytes(read(pc + 5, 4), "little", signed=True)
    elif isa == "arm64":
        success = pc + 4
        word = int.from_bytes(read(pc, 4), "little")
        ac.require(word & 0xff00001f == 0xb5000000, "missing CBNZ x0")
        failure = pc + signed((word >> 5) & 0x7ffff, 19) * 4
    else:
        success = pc + 2
        word = int.from_bytes(read(pc, 2), "little")
        ac.require(word & 0xe383 == 0xe101, "missing C.BNEZ a0")
        off = ((word >> 12 & 1) << 8 | (word >> 10 & 3) << 3 |
               (word >> 5 & 3) << 6 | (word >> 3 & 3) << 1 | (word >> 2 & 1) << 5)
        failure = pc + signed(off, 9)
    ac.require(success < failure, "wrong failure direction")
    read(failure, 2)
    return success, failure


@cache
def caller_image(directory, target, preset, prefix):
    os_name, isa = target.split("-", 1)
    obj = archive_object(directory, preset, prefix, "common", os_name, isa)
    caller = CALLER if CALLER in obj.functions else prefix + CALLER
    if caller not in obj.functions:
        address = obj.text_labels.get(CALLER, obj.text_labels.get(prefix + CALLER))
        ac.require(address is not None, f"{directory}: missing archive {caller}")
        size = archive_object(directory, preset, "", "common", os_name, isa).functions[CALLER].size
        obj.functions[caller] = ac.FuncSym(caller, address, size, True)
    section = ac.normalize_slice(obj, caller)
    transfers = sorted((offset, name.removeprefix("_")) for offset, name, _ in section.relocations
                       if name.endswith("_on_tick"))
    expected = [f"{prefix}lantern_{fork}_on_tick" for fork in ac.FORKS]
    ac.require([name for _, name in transfers] == expected,
               f"{target}/{preset}/{prefix}: unexpected or duplicate fork transfers")
    sites = {name: offset for offset, name in transfers}
    first_relocation = min(offset for offset, _, _ in section.relocations)
    return section.bytes[:first_relocation], sites


def bind(path, target, preset, directory, nm, accelerated, bodies):
    os_name, isa = target.split("-", 1)
    data = path.read_bytes()
    mappings = list(executable_mappings(data, os_name, isa))
    symbols = symbol_addresses(path, nm)

    def read(address, length):
        offsets = [address - start + offset for start, size, offset in mappings
                   if start <= address and address + length <= start + size]
        ac.require(len(offsets) == 1, f"{path}: bad executable extent at {address:#x}")
        return ac.chunk(data, offsets[0], length)

    variants = ("", "lx_") if isa != "riscv64" and path.name.startswith("lantern-") else ("",)
    records = []
    for prefix in variants:
        anchor, sites = caller_image(directory, target, preset, prefix)
        callees = {}
        for name in sites:
            choices = symbols.get(name, set())
            ac.require(len(choices) == 1, f"{path}: missing or ambiguous {name}")
            callees[name] = next(iter(choices))

        candidates = symbols.get(prefix + CALLER, set()) | symbols.get(CALLER, set())
        if not candidates:
            # Mach-O omits local symbols. Use the non-relocated prologue, then check all
            # signed call destinations to distinguish the scalar and accelerated copies.
            candidates = set()
            for start, size, offset in mappings:
                cursor = data.find(anchor, offset, offset + size)
                while cursor != -1:
                    candidates.add(start + cursor - offset)
                    cursor = data.find(anchor, cursor + 1, offset + size)
        callers = []
        for candidate in candidates:
            if read(candidate, len(anchor)) != anchor:
                continue
            if all(signed_call(isa, read, candidate, site)[0] == callees[name]
                   for name, site in sites.items()):
                callers.append(candidate)
        ac.require(len(callers) == 1, f"{path}: ambiguous or incorrect {prefix}{CALLER} dispatch")
        caller, = callers
        transfers = [
            (caller + site - (isa == "x86_64"), caller + site - (isa == "x86_64") + CALL_SIZE[isa])
            for site in sites.values()
        ]
        validate_dispatch(read, isa, transfers)
        publication = transfers[-1][1]
        for _, resume in transfers[:-1]:
            ac.require(resume_target(read, isa, resume) == publication,
                       f"{path}: successful returns do not converge on the publication")
        prepare = transfers[0][0] - COMPARE_BYTES[isa] - len(ARGUMENTS[isa])
        ac.require(read(prepare, len(ARGUMENTS[isa])) == ARGUMENTS[isa],
                   f"{path}: Node caller supplies different buffer pointers or fork selector")
        success, failure = check_return(read, isa, publication)
        profile = "lx" if prefix or accelerated else "scalar"
        base_body = None
        for fork in ac.FORKS:
            name = f"{prefix}lantern_{fork}_on_tick"
            leaf = callees[name]
            expected, relocations = function_image(target, preset, fork, FUNCTION)
            if isa == "riscv64":
                expected = bytearray(expected)
                for off, dest, kind in relocations:
                    ac.require(dest.startswith(".local+") and kind == "R_RISCV_BRANCH",
                               f"{path}: unexpected relocation in {name}")
                    patch_local(expected, off, kind, int(dest.split("+")[1], 0))
                ac.check_riscv_instruction_boundaries(expected)
                ac.require(leaf % 4 == 0 and leaf + len(expected) <= 0x100000000,
                           f"{path}: bad RISC-V leaf placement")
            else:
                ac.require(not relocations, f"{name}: unexpected relocation")
                if isa == "arm64":
                    ac.require(leaf % 4 == 0, "ARM64 placement")
                else:
                    ac.require(0 < leaf < 2**47 - len(expected), "x86-64 placement")
            body = read(leaf, len(expected))
            ac.require(body == expected and (base_body is None or body == base_body),
                       f"{path}: {name} body differs")
            base_body = body
            dest, displacement, operand = signed_call(isa, read, caller, sites[name])
            ac.require(dest == leaf, "on_tick call target")
            records.append(dict(name=FUNCTION, fork=fork, profile=profile, address=leaf,
                                body_sha256=hashlib.sha256(body).hexdigest(),
                                calls=[dict(caller=caller, site_offset=sites[name],
                                            target=dest, caller_sha256=hashlib.sha256(read(prepare, success-prepare)).hexdigest(), success=success, failure=failure,
                                            displacement=displacement, operand=operand.hex())]))
        if isa == "riscv64":
            slide = max(0, 0x80000000 - min(callees.values()))
            ac.require(max(callees.values()) + slide + len(base_body) <= 0x100000000, "outside Sail RAM")
            for rec in records:
                rec["sail_text_slide"] = slide
        if bodies and path.name.startswith("lantern-"):
            (directory / f"on-tick-{preset}-{profile}.bin").write_bytes(base_body)
    return dict(binary=path.name, sha256=hashlib.sha256(data).hexdigest(), target=target,
                preset=preset, bindings=records)


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    reports = [bind(path, target, preset, directory, nm, accelerated, bodies)
               for path, preset, accelerated in profiles(directory, target)
               if all_binaries or path.name.startswith("lantern-")]
    ac.require(reports, f"no linked products for {target}")
    return reports


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--target", required=True, choices=TARGETS)
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--all-binaries", action="store_true")
    parser.add_argument("--write-bodies", action="store_true")
    args = parser.parse_args()
    for report in check_target(args.directory, args.target, args.nm, args.write_bodies, args.all_binaries):
        print(json.dumps(report, sort_keys=True))
