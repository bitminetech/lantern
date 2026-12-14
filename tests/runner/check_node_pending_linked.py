#!/usr/bin/env python3
"""Bind the Node pending view and both of its fork dispatch callers to linked executable bytes."""

import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_active_validator_indices_link import executable_mappings, uint8s
from check_get_seed_linked import function_image, profiles, signed_call
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses

FUNCTION = "lantern_node_pending"
CALLERS = ("lantern_api_pending_json", "lantern_node_api_chunk_run")
LAYOUT = {
    "BeaconState_pending_deposits": "deposits",
    "BeaconState_pending_partial_withdrawals": "partialWithdrawals",
    "BeaconState_pending_consolidations": "consolidations",
    "BeaconState_builder_pending_payments": "builderPayments",
    "BeaconState_builder_pending_withdrawals": "builderWithdrawals",
}
FIELDS = {
    "PendingDeposit__mem": 192,
    "PendingDeposit_pubkey": 0,
    "PendingDeposit_withdrawal_credentials": 48,
    "PendingDeposit_amount": 80,
    "PendingDeposit_signature": 88,
    "PendingDeposit_slot": 184,
    "PendingPartialWithdrawal__mem": 24,
    "PendingPartialWithdrawal_validator_index": 0,
    "PendingPartialWithdrawal_amount": 8,
    "PendingPartialWithdrawal_withdrawable_epoch": 16,
    "PendingConsolidation__mem": 16,
    "PendingConsolidation_source_index": 0,
    "PendingConsolidation_target_index": 8,
    "BuilderPendingPayment__mem": 56,
    "BuilderPendingPayment_weight": 0,
    "BuilderPendingPayment_withdrawal": 8,
    "BuilderPendingPayment_proposer_index": 48,
    "BuilderPendingWithdrawal__mem": 40,
    "BuilderPendingWithdrawal_fee_recipient": 0,
    "BuilderPendingWithdrawal_amount": 24,
    "BuilderPendingWithdrawal_builder_index": 32,
}
LIMITS = {
    "PENDING_DEPOSITS_LIMIT": "deposits",
    "PENDING_PARTIAL_WITHDRAWALS_LIMIT": "partialWithdrawals",
    "PENDING_CONSOLIDATIONS_LIMIT": "consolidations",
}
MODULE = {"x86_64": "X86_64", "arm64": "ARM64", "riscv64": "RISCV64"}


@cache
def caller_image(directory, target, preset, prefix, caller):
    os_name, isa = target.split("-", 1)
    obj = archive_object(directory, preset, prefix, "common", os_name, isa)
    section = ac.normalize_slice(obj, caller)
    sites = {
        name.removeprefix("_"): offset for offset, name, _ in section.relocations
        if name.endswith("_node_pending")
    }
    expected = {f"{prefix}lantern_{fork}_node_pending" for fork in ac.FORKS}
    ac.require(sites.keys() == expected, f"{target}/{preset}/{prefix}: unexpected fork transfers")
    first_relocation = min(offset for offset, _, _ in section.relocations)
    return section.bytes[:first_relocation], sites


def layout_checks(directory, target, nm):
    _, isa = target.split("-", 1)
    checks = []
    for preset in ac.PRESETS:
        for profile in ("",) if isa == "riscv64" else ("", "-lx"):
            archive = directory / f"liblantern-{preset}{profile}.a"
            output = subprocess.check_output([nm, "-A", "--defined-only", str(archive)], text=True)
            definitions = {}
            names = set(LAYOUT) | set(FIELDS) | set(LIMITS) | {"BeaconState__fixed", "SLOTS_PER_EPOCH"}
            for line in output.splitlines():
                row = line.split()
                if len(row) == 4 and row[2].lower() == "a" and row[3] in names:
                    member = row[0].rstrip(":").rsplit(":", 1)[-1]
                    key = (member, row[3])
                    ac.require(key not in definitions, f"{archive}: duplicate {key}")
                    definitions[key] = int(row[1], 16)
            for fork in ac.FORKS:
                member = f"{fork}.o"
                fixed = definitions[(member, "BeaconState__fixed")]
                checks.append(f"example : NodePending.fixedBytes .{preset} .{fork} = {fixed} := by decide")
                for name, kind in LAYOUT.items():
                    available = (fork == "gloas" if kind.startswith("builder") else fork in ("electra", "fulu", "gloas"))
                    ac.require(((member, name) in definitions) == available,
                               f"{archive}: unexpected {name} availability in {fork}")
                    if available:
                        value = definitions[(member, name)]
                        checks.append(f"example : NodePending.field .{preset} .{fork} .{kind} = {value} := by decide")
                if fork in ("electra", "fulu"):
                    for name, kind in LIMITS.items():
                        value = definitions[(member, name)]
                        checks.append(f"example : NodePending.queueLimit .{preset} .{fork} .{kind} = some {value} := by decide")
                if fork == "gloas":
                    for kind in LIMITS.values():
                        checks.append(f"example : NodePending.queueLimit .{preset} .{fork} .{kind} = none := by decide")
                    count = definitions[(member, "SLOTS_PER_EPOCH")] * 2
                    checks.append(f"example : NodePending.paymentCount .{preset} = {count} := by decide")
                if fork in ("electra", "fulu", "gloas"):
                    for name, value in FIELDS.items():
                        if fork == "gloas" or not name.startswith("Builder"):
                            ac.require(definitions[(member, name)] == value,
                                       f"{archive}: mismatched {name} in {fork}")
    return checks


def link_local_branches(body, relocations):
    output = bytearray(body)
    for off, target, kind in relocations:
        ac.require(target.startswith(".local+"), f"unexpected pending transfer to {target}")
        destination = int(target.removeprefix(".local+"), 0)
        delta = destination - off
        ac.require(0 <= destination < len(body) and delta % 2 == 0,
                   f"bad pending branch extent {off:#x} → {destination:#x}")
        if kind == "R_RISCV_BRANCH":
            ac.require(-4096 <= delta < 4096, "pending B displacement out of range")
            old = int.from_bytes(output[off:off + 4], "little")
            ac.require(old & 0x7f == 0x63, "pending B relocation is on the wrong opcode")
            imm = delta & 0x1fff
            bits = ((imm & 0x1000) << 19) | ((imm & 0x7e0) << 20)
            bits |= ((imm & 0x1e) << 7) | ((imm & 0x800) >> 4)
            output[off:off + 4] = ((old & ~0xfe000f80) | bits).to_bytes(4, "little")
        elif kind == "R_RISCV_RVC_BRANCH":
            ac.require(-256 <= delta < 256, "pending CB displacement out of range")
            old = int.from_bytes(output[off:off + 2], "little")
            ac.require(old & 0xe003 in (0xc001, 0xe001), "pending CB relocation has the wrong opcode")
            imm = delta & 0x1ff
            bits = ((imm & 0x100) << 4) | ((imm & 0x18) << 7) | ((imm & 0xc0) >> 1)
            bits |= ((imm & 6) << 2) | ((imm & 0x20) >> 3)
            output[off:off + 2] = ((old & ~0x1c7c) | bits).to_bytes(2, "little")
        elif kind == "R_RISCV_RVC_JUMP":
            ac.require(-2048 <= delta < 2048, "pending CJ displacement out of range")
            old = int.from_bytes(output[off:off + 2], "little")
            ac.require(old & 0xe003 == 0xa001, "pending CJ relocation has the wrong opcode")
            imm = delta & 0xfff
            bits = ((imm & 0x800) << 1) | ((imm & 0x10) << 7) | ((imm & 0x300) << 1)
            bits |= ((imm & 0x400) >> 2) | ((imm & 0x40) << 1) | ((imm & 0x80) >> 1)
            bits |= ((imm & 0xe) << 2) | ((imm & 0x20) >> 3)
            output[off:off + 2] = ((old & ~0x1ffc) | bits).to_bytes(2, "little")
        else:
            ac.require(False, f"unexpected pending branch relocation {kind}")
    return bytes(output)


def bind(path, target, preset, directory, nm, accelerated):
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
    records, claims = [], []
    for prefix in variants:
        for caller_name in CALLERS:
            anchor, sites = caller_image(directory, target, preset, prefix, caller_name)
            callees = {}
            for name in sites:
                choices = symbols.get(name, set())
                ac.require(len(choices) == 1, f"{path}: missing or ambiguous {name}")
                callees[name] = next(iter(choices))

            candidates = symbols.get(caller_name, set())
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
            ac.require(len(callers) == 1, f"{path}: ambiguous or incorrect {prefix}{caller_name} dispatch")
            caller, = callers
            for fork in ac.FORKS:
                name = f"{prefix}lantern_{fork}_node_pending"
                leaf = callees[name]
                expected, relocations = function_image(target, preset, fork, FUNCTION)
                actual = read(leaf, len(expected))
                ac.require(isa == "riscv64" or not relocations, f"{path}: unexpected {name} relocations")
                linked = link_local_branches(expected, relocations)
                ac.require(actual == linked, f"{path}: {name} linked body differs")
                site = sites[name]
                destination, displacement, operand = signed_call(isa, read, caller, site)
                record = dict(fork=fork, profile="accelerated" if prefix or accelerated else "scalar",
                              caller=caller, caller_name=caller_name, site_offset=site, leaf=leaf, body=actual.hex(),
                              call_displacement=displacement, call_operand=operand.hex())
                match = {"arm64": "imageBytes", "riscv64": "linkedImage", "x86_64": "image"}[isa]
                claims.append(f"example : ({match} .{preset} .{fork}).data.toList = {uint8s(actual)} := by decide")
                placement = leaf
                call_site = caller + site
                packed = int.from_bytes(operand, "little")
                if isa == "x86_64":
                    displacement_lean = f"((({packed}#32 : BitVec 32).toInt))"
                    call_site += 4
                elif isa == "arm64":
                    displacement_lean = f"(4 * ((({packed}#32 : BitVec 32).setWidth 26).toInt))"
                else:
                    displacement_lean = (f"(4096 * ((({packed & 0xffffffff}#32 : BitVec 32).extractLsb' 12 20).toInt)"
                                         f" + ((({packed >> 32}#32 : BitVec 32).extractLsb' 20 12).toInt))")
                    ac.require((call_site + displacement) % 2 == 0, f"{path}: RV64 call clears a set address bit")
                claims.append(f"example : ({call_site} : Int) + {displacement_lean} = {leaf} := by decide")
                if isa == "riscv64":
                    # The executable is linked below the RAM floor. One public uniform bias
                    # retains the signed displacements and places the exact fetched bytes in RAM.
                    bias = 0 if leaf >= 0x80000000 else 0x80000000
                    fetch_size = len(actual) + 2
                    tail = read(leaf, fetch_size)[len(actual):]
                    ac.require(leaf % 4 == 0 and 0x80000000 <= leaf + bias < leaf + bias + fetch_size <= 0x100000000,
                               f"{path}: cannot place {name} in Sail RAM")
                    placement = leaf + bias
                    record.update(sail_base=placement, fetch_bytes=fetch_size, tail=tail.hex())
                    claims.append(f"example : fetchBytes .{preset} .{fork} = {fetch_size} := by decide")
                    claims.append(f"example : ({call_site + bias} : Int) + {displacement_lean} = {placement} := by decide")
                elif isa == "arm64":
                    ac.require(leaf % 4 == 0, f"{path}: unaligned {name}")
                elif isa == "x86_64":
                    ac.require(0 <= leaf < leaf + len(actual) <= 2**47,
                               f"{path}: noncanonical {name} executable span")
                claims.append(f"example : PlacementWitness .{preset} .{fork} {placement} :="
                              f" nonVacuityAt .{preset} .{fork} {placement} (by decide)")
                records.append(record)
    return dict(binary=str(path), binary_sha256=hashlib.sha256(data).hexdigest(),
                target=target, preset=preset, bindings=records), claims


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="target's freshly linked production and corpus products")
    parser.add_argument("--target", required=True)
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--report", required=True, type=Path)
    parser.add_argument("--lean", type=Path)
    parser.add_argument("--bodies", type=Path, help="emit the verified native leaf images for mapped execution")
    args = parser.parse_args()
    _, isa = args.target.split("-", 1)
    claims = layout_checks(args.directory, args.target, args.nm)
    reports = []
    for path, preset, accelerated in profiles(args.directory, args.target):
        report, checked = bind(path, args.target, preset, args.directory, args.nm, accelerated)
        reports.append(report)
        claims.extend(checked)
    if args.bodies:
        args.bodies.mkdir(parents=True, exist_ok=True)
        for preset in ac.PRESETS:
            for fork in ac.FORKS:
                bodies = {bytes.fromhex(b["body"]) for r in reports if r["preset"] == preset
                          for b in r["bindings"] if b["fork"] == fork}
                ac.require(len(bodies) == 1, f"{args.target}/{preset}/{fork}: variant images disagree")
                body, = bodies
                (args.bodies / f"node-pending-{preset}-{fork}.bin").write_bytes(body)
    args.report.write_text(json.dumps(reports, indent=2) + "\n", encoding="utf-8")
    if args.lean:
        module = MODULE[isa]
        prefix = f"Lantern.Proofs.{module}.{FUNCTION}"
        args.lean.write_text(
            f"import LanternProofs.{module}.{FUNCTION}.Placement\n"
            f"open Lantern.Reference {prefix}\n\n"
            "set_option maxRecDepth 8192\n\n" +
            "\n".join(dict.fromkeys(claims)) + "\n", encoding="utf-8")
    print(f"{args.target}: {sum(len(r['bindings']) for r in reports)} linked pending dispatches in {len(reports)} products")


if __name__ == "__main__":
    main()
