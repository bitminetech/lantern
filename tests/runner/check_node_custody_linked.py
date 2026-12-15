#!/usr/bin/env python3
"""Bind the Node CUSTODY and its fork dispatch to linked executable bytes."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_active_validator_indices_link import executable_mappings
from check_committee_cache_init_linked import validate_dispatch
from check_committee_cache_size_linked import resume_target, riscv_b_displacement, signed
from check_get_seed_linked import function_image, profiles, signed_call
from check_seen_size_linked import archive_object
from check_node_fork_linked import fork_caller_abi
from check_sha256_short_linked import symbol_addresses

FUNCTION = "lantern_node_custody"
CALLER = "lantern_node_run"
from check_sha256_at_linked import patch_local
from check_node_store_slot_linked import TARGETS

COMPARE_BYTES = {"x86_64": 6, "arm64": 8, "riscv64": 6}
CALL_SIZE = {"x86_64": 5, "arm64": 4, "riscv64": 8}
FORK_ARGUMENTS = {
    "x86_64": bytes.fromhex("498b7d30 488db3d8020000"),
    "arm64": bytes.fromhex("c01a40f9 61620b91"),
    "riscv64": bytes.fromhex("03350a03 9385842d"),
}
ARGUMENTS = {
    "x86_64": bytes.fromhex("4989c2 4c89ef 4889de 488d942480000000 488d8c2488000000"),
    "arm64": bytes.fromhex("ef0300aa e00316aa e10313aa e2030391 e3230391"),
    "riscv64": bytes.fromhex("aa8f 5285 a685 9010 b410"),
}
PUBLICATION = {
    "x86_64": bytes.fromhex("488b4c2408 488b842488000000 48894178 31c0"),
    "arm64": bytes.fromhex("e96740f9 293f00f9 000080d2"),
    "riscv64": bytes.fromhex("a672 23bc5b06 0145"),
}
FAILURE = {
    "x86_64": bytes.fromhex("488b4c2408 48894148 31c0"),
    "arm64": bytes.fromhex("202700f9 000080d2"),
    "riscv64": bytes.fromhex("23b4ab04 0145"),
}
CALLER_RETURN = {
    "x86_64": bytes.fromhex("4881c448010000 415f415e415d415c5d5bc3"),
    "arm64": bytes.fromhex("fb7345a9 f96b44a9 f76343a9 f55b42a9 f35341a9 fd7bd9a8 c0035fd6"),
    "riscv64": bytes.fromhex("9270b2745279f279166ab66a566bf66b167cb67c567d19618280"),
}


def check_return(read, isa, pc):
    """Only successful calls may publish the local word as NodeEvent.index."""
    if isa == "x86_64":
        ac.require(read(pc, 5) == bytes.fromhex("4885c00f85"), "missing JNE status guard")
        success = pc + 9
        failure = success + int.from_bytes(read(pc + 5, 4), "little", signed=True)
    else:
        success = pc + 4
        word = int.from_bytes(read(pc, 4), "little")
        if isa == "arm64":
            ac.require(word & 0xff00001f == 0xb5000000, "missing CBNZ x0")
            failure = pc + signed((word >> 5) & 0x7ffff, 19) * 4
        else:
            ac.require(word & 0x1fff07f == 0x51063, "missing BNE a0, zero")
            failure = pc + riscv_b_displacement(word)
    for address, block in ((success, PUBLICATION), (failure, FAILURE)):
        expected = block[isa] + CALLER_RETURN[isa]
        ac.require(read(address, len(expected)) == expected, "wrong custody publication or return")
    return success, failure


def caller_image(directory, target, preset, prefix):
    os_name, isa = target.split("-", 1)
    obj = archive_object(directory, preset, prefix, "common", os_name, isa)
    caller = prefix + CALLER
    if caller not in obj.functions:
        address = obj.text_labels.get(caller, obj.text_labels.get("_" + caller))
        ac.require(address is not None, f"{directory}: missing archive {caller}")
        end = min((sym.offset for sym in obj.functions.values() if sym.offset > address),
                  default=len(obj.text))
        obj.functions[caller] = ac.FuncSym(caller, address, end - address, True)
    section = ac.normalize_slice(obj, caller)
    fork_name = "lantern_node_fork"
    fork_symbol = obj.functions.get(prefix + fork_name, obj.functions.get(fork_name))
    fork_delta = fork_symbol.offset - obj.functions[caller].offset
    transfers = sorted((offset, name.removeprefix("_")) for offset, name, _ in section.relocations
                       if name.endswith("_node_custody"))
    expected = [f"{prefix}lantern_{fork}_node_custody" for fork in ac.FORKS]
    ac.require([name for _, name in transfers] == expected,
               f"{target}/{preset}/{prefix}: unexpected or duplicate fork transfers")
    sites = {name: offset for offset, name in transfers}
    first_relocation = min(offset for offset, _, _ in section.relocations)
    return section.bytes[:first_relocation], sites, fork_delta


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
        anchor, sites, fork_delta = caller_image(directory, target, preset, prefix)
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
        _, _, fork_setup, fork_output = fork_caller_abi(isa, read(caller, 32), CALLER)
        selector_resume = prepare - len(fork_output)
        selector_call = selector_resume - CALL_SIZE[isa]
        selector_destination, _, _ = signed_call(isa, read, selector_call, int(isa == "x86_64"))
        selector_targets = symbols.get("lantern_node_fork", set()) | symbols.get(prefix + "lantern_node_fork", set())
        ac.require(selector_destination in (selector_targets or {caller + fork_delta}),
                   f"{path}: wrong Node fork selector")
        selector_setup = FORK_ARGUMENTS[isa] + fork_setup
        selector_args = selector_call - len(selector_setup)
        ac.require(read(selector_args, len(selector_setup)) == selector_setup and
                   read(selector_resume, len(fork_output)) == fork_output,
                   f"{path}: Node caller supplies a different slot, schedule or output")
        success, failure = check_return(read, isa, publication)
        profile = "lx" if prefix or accelerated else "scalar"
        base_body = None
        for fork in ac.FORKS:
            name = f"{prefix}lantern_{fork}_node_custody"
            leaf = callees[name]
            expected, relocations = function_image(target, preset, fork, FUNCTION)
            if isa == "riscv64":
                expected = bytearray(expected)
                for off, dest, kind in relocations:
                    ac.require(dest.startswith(".local+") and kind == "R_RISCV_BRANCH",
                               f"{path}: unexpected relocation in {name}")
                    patch_local(expected, off, kind, int(dest.split("+")[1], 0))
                ac.check_riscv_instruction_boundaries(expected)
                ac.require(leaf % 2 == 0 and leaf + len(expected) <= 0x100000000,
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
            ac.require(dest == leaf, "custody call target")
            records.append(dict(name=FUNCTION, fork=fork, profile=profile, address=leaf,
                                body_sha256=hashlib.sha256(body).hexdigest(),
                                calls=[dict(caller=caller, site_offset=sites[name],
                                            selector=selector_destination, success=success, failure=failure,
                                            displacement=displacement, operand=operand.hex())]))
        if bodies and path.name.startswith("lantern-"):
            (directory / f"node-custody-{preset}-{profile}.bin").write_bytes(base_body)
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
