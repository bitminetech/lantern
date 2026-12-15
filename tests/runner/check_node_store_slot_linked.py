#!/usr/bin/env python3
"""Bind the node slot leaf and all callers to their linked instruction images."""

import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_active_validator_indices_link import executable_mappings
from check_get_seed_linked import function_image, profiles, sign_extend, signed_call
from check_metrics_observe_linked import mapped_reader
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses
from check_zero_linked import bind_body as bind_zero_body, modeled_image as modeled_zero_image

from node_fork_callers import CALL_COUNTS as NODE_FORK_CALLERS, LOCAL_BYTES as NODE_FORK_LOCALS

LEAF = "lantern_node_store_slot"
ANCHOR = "lantern_node_sig_input"
TARGETS = tuple(f"{os}-{isa}" for isa, systems in ac.OSES.items() for os in systems)
CALL_BYTES = {"x86_64": 5, "arm64": 4, "riscv64": 8}
RV_BRANCHES = ((12, 76), (24, 76), (56, 68), (72, 36))
RV_ZERO_CALLS = {
    "lantern_node_request": 1,
    "lantern_node_status_bytes": 1,
    "lantern_node_message": 1,
    "lantern_node_notice": 1,
    "lantern_node_run": 3,
    "lantern_node_api_view": 1,
    "lantern_node_publish": 2,
}
MULTIPLE = {
    "node_drop_sidecars": 2, "node_lacks_sidecars": 2, "node_sidecar_ask": 2,
    "node_backfill_ask": 2, "node_event": 2, "node_request": 8,
    "node_status_bytes": 2, "node_subscribe": 2, "node_message": 2,
    "node_sync": 3, "node_run": 5, "node_publish": 2, "node_api_event": 10,
}
SINGLE = """
node_sig_input node_pool_checks node_shed node_gossip_shed node_import_now
node_engine_next node_engine_failed node_payload_retry node_engine_read node_early
node_vote_due node_short_columns node_head node_serve_slot
node_attnets node_subnets_want node_syncnets_want
node_custody_due node_message_bytes node_message_run node_status_refresh
node_sidecar_retry node_envelope_fetch node_notice node_run_vote node_api_view
node_api_rewards_state node_api_state node_proposer_put node_registration_put
node_eth1_check_due node_eth1_next node_eth1_block_add metrics_node
""".split()


def expected_counts(isa):
    counts = {**dict.fromkeys(SINGLE, 1), **MULTIPLE}
    if isa == "arm64":
        counts["node_api_event"] = 9
    return {"lantern_" + name: count for name, count in counts.items()}


def u16(value):
    return struct.pack("<H", value)


def u32(value):
    return struct.pack("<I", value)


def x86_stack(op, reg, offset):
    mod = 0 if offset == 0 else 1 if offset < 128 else 2
    prefix = bytes((0x48 | (4 if reg >= 8 else 0), op, (mod << 6) | ((reg & 7) << 3) | 4, 0x24))
    return prefix + offset.to_bytes((0, 1, 4)[mod], "little")


def x86_wrapper(raw, name):
    pushes = bytes.fromhex("53554154415541564157")
    begin = len(pushes) if raw.startswith(pushes) else 0
    sub = raw[begin:begin + 3]
    ac.require(sub in (b"\x48\x83\xec", b"\x48\x81\xec"), f"{name}: expected fixed frame")
    width = 1 if sub[1] == 0x83 else 4
    end = begin + 3 + width
    stack = int.from_bytes(raw[begin + 3:end], "little", signed=True)
    extra = NODE_FORK_LOCALS["x86_64"] if name in NODE_FORK_CALLERS else 0
    slot = stack - 56 - extra
    ac.require(slot >= 0 and slot % 16 == 0 and stack < 4096, f"{name}: bad slot frame")
    regs = (7, 6, 8, 9)
    store_move = "4c89e7" if name == "lantern_metrics_node" else "4889ef"
    before = bytes.fromhex(store_move) + b"".join(
        x86_stack(0x89, reg, slot + 8 * i) for i, reg in enumerate(regs, 1)
    ) + bytes.fromhex("488d7f08") + x86_stack(0x8d, 6, slot)
    zero = x86_stack(0xc7, 0, slot) + bytes(4)
    after = bytes.fromhex("4885c074") + bytes([len(zero)]) + zero + x86_stack(0x8b, 0, slot)
    after += b"".join(x86_stack(0x8b, reg, slot + 8 * i) for i, reg in enumerate(regs, 1))
    return raw[:end], slot, before, after, None


def arm_stack(op, reg, offset):
    return u32(op | ((offset // 8) << 10) | (31 << 5) | reg)


def arm_wrapper(raw, name):
    frame, = struct.unpack_from("<I", raw)
    ac.require(frame & 0xffc07fff == 0xa9807bfd, f"{name}: expected frame-chain save")
    allocation = -8 * sign_extend((frame >> 15) & 0x7f, 7)
    end = 4
    if name == "lantern_metrics_node":
        end = 32
        outgoing, = struct.unpack_from("<I", raw, end - 4)
        ac.require(outgoing & 0xffc003ff == 0xd10003ff, f"{name}: expected fixed outgoing area")
        allocation += (outgoing >> 10) & 0xfff
    extra = NODE_FORK_LOCALS["arm64"] if name in NODE_FORK_CALLERS else 0
    slot = allocation - 48 - extra
    ac.require(slot >= 16 and slot % 16 == 0 and allocation < 4096, f"{name}: bad slot frame")
    regs = (1, 11, 12, 13, 14)
    before = u32(0xaa1403e0) + b"".join(
        arm_stack(0xf9000000, reg, slot + 8 * i) for i, reg in enumerate(regs, 1)
    ) + u32(0x91002000) + u32(0x910003e1 | (slot << 10))
    after = u32(0xb4000040) + arm_stack(0xf9000000, 31, slot) + arm_stack(0xf9400000, 0, slot)
    after += b"".join(arm_stack(0xf9400000, reg, slot + 8 * i) for i, reg in enumerate(regs, 1))
    return raw[:end], slot, before, after, None


def rv_store(reg, offset):
    if offset < 512:
        return u16(0xe002 | ((offset & 56) << 7) | ((offset & 448) << 1) | (reg << 2))
    return u32(0x13023 | ((offset & 31) << 7) | ((offset >> 5) << 25) | (reg << 20))


def rv_load(reg, offset):
    if offset < 512 and reg:
        return u16(0x6002 | ((offset & 32) << 7) | ((offset & 24) << 2)
                   | ((offset & 448) >> 4) | (reg << 7))
    return u32(0x13003 | (reg << 7) | (offset << 20))


def rv_stack_address(slot, reg=11):
    if slot:
        return u16(((slot & 48) << 7) | ((slot & 960) << 1) | ((slot & 8) << 2)
                   | ((reg - 8) << 2))
    return u16(0x800a | (reg << 7))  # c.mv reg,sp


def rv_wrapper(raw, name):
    first, = struct.unpack_from("<H", raw)
    save = 2 if first & 3 != 3 else 4
    if save == 2:
        ac.require(first & 0xef83 == 0x6101, f"{name}: expected c.addi16sp")
        immediate = (((first >> 12) & 1) << 9 | ((first >> 6) & 1) << 4 |
                     ((first >> 5) & 1) << 6 | ((first >> 3) & 3) << 7 |
                     ((first >> 2) & 1) << 5)
        allocation = -sign_extend(immediate, 10)
    else:
        word, = struct.unpack_from("<I", raw)
        ac.require(word & 0xfffff == 0x10113, f"{name}: expected addi sp,sp")
        allocation = -sign_extend(word >> 20, 12)
    slot_and_fork = 48 + (NODE_FORK_LOCALS["riscv64"] if name in NODE_FORK_CALLERS else 0)
    choices = [slot for slot in range(0, 1024, 16) if raw[save:].startswith(rv_store(1, slot + slot_and_fork))]
    ac.require(len(choices) == 1, f"{name}: expected saved return above slot area")
    slot, = choices
    ac.require(allocation - slot - slot_and_fork in (16, 96), f"{name}: bad slot frame")
    end = save + len(rv_store(1, slot + slot_and_fork))
    regs = (11, 28, 29, 30)
    before = u16(0x854a) + b"".join(rv_store(reg, slot + 8 * i) for i, reg in enumerate(regs, 1))
    before += u16(0x0521) + rv_stack_address(slot)
    zero = rv_store(0, slot)
    if len(zero) == 2:
        branch = u16(0xc111)
    else:
        branch = u16(0xc119)
    after = branch + zero + rv_load(10, slot)
    after += b"".join(rv_load(reg, slot + 8 * i) for i, reg in enumerate(regs, 1))
    return raw[:end], slot, before, after, allocation - 8


@cache
def model_image(target, preset):
    body, relocs = function_image(target, preset, None, LEAF)
    if target != "linux-riscv64":
        ac.require(not relocs, "unexpected store slot relocation")
        return body
    wanted = [(off, f".local+{dest:#x}", "R_RISCV_BRANCH") for off, dest in RV_BRANCHES]
    ac.require(relocs == wanted, "unexpected RV64 store slot relocations")
    linked = bytearray(body)
    for off, dest in RV_BRANCHES:
        word, = struct.unpack_from("<I", body, off)
        ac.require(word & 0xfe000f80 == 0 and word & 0x7f == 0x63,
                   f"expected unrelocated B-type at +{off:#x}")
        delta = dest - off
        word |= ((delta >> 12 & 1) << 31 | (delta >> 5 & 63) << 25 |
                 (delta >> 1 & 15) << 8 | (delta >> 11 & 1) << 7)
        struct.pack_into("<I", linked, off, word)
    ac.check_riscv_instruction_boundaries(linked)
    return bytes(linked)


def locate(raw, before, insn_bytes):
    starts = []
    position = raw.find(before)
    while position != -1:
        starts.append(position + len(before))
        position = raw.find(before, position + insn_bytes)
    return starts


def decoded_calls(isa, raw, base, leaf):
    """Locate direct transfers targeting the leaf independently of wrapper shape."""
    matches = []
    alignment = {"x86_64": 1, "arm64": 4, "riscv64": 2}[isa]
    length = CALL_BYTES[isa]
    for i in range(0, len(raw) - length + 1, alignment):
        if isa == "x86_64" and raw[i] != 0xe8:
            continue
        if isa == "arm64" and raw[i + 3] >> 2 != 0x25:
            continue
        if isa == "riscv64" and raw[i] != 0x97:
            continue
        try:
            dest, _, _ = signed_call(isa, lambda p, n: raw[p:p + n], i, int(isa == "x86_64"))
        except ac.ArtifactError:
            continue
        if base + dest == leaf:
            matches.append(i)
    return matches


@cache
def caller_geometry(directory, target, preset, prefix):
    os_name, isa = target.split("-", 1)
    obj = archive_object(directory, preset, prefix, "common", os_name, isa)
    scalar = archive_object(directory, preset, "", "common", os_name, isa)
    anchor = obj.text_labels[prefix + ANCHOR]
    leaf = obj.functions[LEAF].offset
    zero = "lantern_zero"
    callers = {}
    counts = expected_counts(isa)
    shape = {"x86_64": x86_wrapper, "arm64": arm_wrapper, "riscv64": rv_wrapper}[isa]
    callable_relocs = {"rel32", "call", "R_RISCV_CALL", "R_RISCV_CALL_PLT"}
    for name, count in counts.items():
        label = prefix + name if prefix + name in obj.text_labels else name
        start = obj.text_labels[label]
        size = obj.functions[label].size if label in obj.functions else scalar.functions[name].size
        raw = ac.chunk(obj.text, start, size)
        prologue, slot, before, after, padding = shape(raw, name)
        sites = locate(raw, before, 1)
        ac.require(len(sites) == count, f"{target}/{preset}/{prefix}{name}: expected {count} ABI setups, got {sites}")
        relocated = [
            r.offset - start - (isa == "x86_64") for r in obj.relocations
            if start <= r.offset < start + size and r.target.removeprefix("_") in (LEAF, prefix + LEAF)
            and ac._canonical_reloc_kind(isa, r.kind) in callable_relocs
        ]
        direct = decoded_calls(isa, raw, start, leaf)
        ac.require(sorted(set(direct + relocated)) == sites, f"{name}: unexpected archive-local slot transfers")
        padding_checks = None
        if isa == "riscv64" and name in RV_ZERO_CALLS:
            zero_sites = [
                r.offset - start for r in obj.relocations
                if start <= r.offset < start + size and r.target == zero
                and ac._canonical_reloc_kind(isa, r.kind) in callable_relocs
            ]
            if zero in obj.text_labels:
                zero_sites += decoded_calls(isa, raw, start, obj.text_labels[zero])
            zero_sites = sorted(set(zero_sites))
            ac.require(len(zero_sites) == RV_ZERO_CALLS[name],
                       f"{name}: unexpected zero length-pointer call count")
            setup = rv_store(11, padding) + u16(0x85aa) + rv_stack_address(padding, 10)
            ac.require(all(raw[i - len(setup):i] == setup for i in zero_sites),
                       f"{name}: zero length word does not occupy the ABI padding")
            padding_checks = setup, zero_sites
        callers[name] = start - anchor, size, prologue, slot, before, after, sites, padding_checks
    return leaf - anchor, callers


def bind(binary, target, preset, accelerated, nm):
    os_name, isa = target.split("-", 1)
    raw = binary.read_bytes()
    segments = tuple(executable_mappings(raw, os_name, isa))
    read = mapped_reader(raw, segments, binary)
    symbols = symbol_addresses(binary, nm)
    archive = binary.parent
    expected = model_image(target, preset)
    prefixes = ("", "lx_") if isa != "riscv64" and binary.name.startswith("lantern-") else ("",)

    def named(name):
        candidates = symbols.get(name, ())
        ac.require(len(candidates) == 1, f"{binary}: expected one {name}")
        return next(iter(candidates))

    entries = []
    for prefix in prefixes:
        relative_leaf, geometry = caller_geometry(archive, target, preset, prefix)
        anchor = named(prefix + ANCHOR)
        leaf = named(LEAF) if isa == "riscv64" else anchor + relative_leaf
        ac.require(read(leaf, len(expected)) == expected, f"{binary}: {prefix}node slot image differs")
        bias = 0
        if isa == "riscv64":
            bias = 0 if leaf >= 0x80000000 else 0x80000000
            ac.require(0x80000000 <= leaf + bias <= 0x100000000 - 576,
                       f"{binary}: node slot entry outside Sail RAM")
        elif isa == "x86_64":
            ac.require(0x4000 <= leaf < 2**47 - 512, f"{binary}: noncanonical node slot entry")
        alignment = {"x86_64": 1, "arm64": 4, "riscv64": 2}[isa]
        ac.require(leaf % alignment == 0, f"{binary}: unaligned node slot entry")
        calls = []
        padding_calls = []
        zero_entry = None
        for name, (delta, size, prologue, slot, before, after, sites, padding_checks) in geometry.items():
            caller = named(name) if isa == "riscv64" else anchor + delta
            named_caller = symbols.get(prefix + name, ())
            if named_caller:
                ac.require(caller in named_caller, f"{binary}: unexpected {prefix}{name} entry")
            body = read(caller, size)
            ac.require(body.startswith(prologue), f"{binary}: {prefix}{name} frame differs")
            ac.require(decoded_calls(isa, body, caller, leaf) == sites,
                       f"{binary}: {prefix}{name} has different slot transfers")
            if padding_checks:
                setup, zero_sites = padding_checks
                if zero_entry is None:
                    zero_entry, _, _ = signed_call(isa, read, caller + zero_sites[0], 0)
                    ac.require(zero_entry in symbols.get("lantern_zero", ()),
                               f"{binary}: the padding call must reach a zero leaf")
                    image, relocs = modeled_zero_image(isa, os_name, preset)
                    bind_zero_body(isa, image, relocs, read(zero_entry, len(image)), zero_entry)
                ac.require(decoded_calls(isa, body, caller, zero_entry) == zero_sites,
                           f"{binary}: {name} has different zero transfers")
                for index in zero_sites:
                    ac.require(body[index - len(setup):index] == setup,
                               f"{binary}: {name} zero length word does not occupy the ABI padding")
                    padding_calls.append(dict(caller=name, site=caller + index, entry=zero_entry))
            for index in sites:
                site = caller + index
                resume = site + CALL_BYTES[isa]
                destination, displacement, value = signed_call(isa, read, site, int(isa == "x86_64"))
                ac.require(destination == leaf, f"{binary}: {prefix}{name} wrong slot target")
                ac.require(isa != "riscv64" or (site + displacement) % 2 == 0,
                           f"{binary}: slot call clears a set address bit")
                ac.require(read(site - len(before), len(before)) == before and read(resume, len(after)) == after,
                           f"{binary}: {prefix}{name} wrong slot pointer setup, status check, or restore")
                calls.append(dict(caller=name, entry=caller, site=site, resume=resume,
                                  slot_offset=slot, displacement=displacement, operand=value.hex()))
        entries.append(dict(profile="lx" if prefix or accelerated else "scalar", entry=leaf, bias=bias,
                            size=len(expected), sha256=hashlib.sha256(expected).hexdigest(), calls=calls,
                            zero_padding_calls=padding_calls))
    if os_name != "macos":
        ac.require({entry["entry"] for entry in entries} == symbols.get(LEAF, set()),
                   f"{binary}: unbound node slot entry")
    return dict(binary=binary.name, file_sha256=hashlib.sha256(raw).hexdigest(), target=target,
                preset=preset, mappings=segments, bindings=entries)


def check_target(directory, target, nm="llvm-nm", apps_only=True):
    for path, preset, accelerated in profiles(directory, target):
        if apps_only and not path.name.startswith("lantern-"):
            continue
        yield bind(path, target, preset, accelerated, nm)


def signed_expression(isa, operand):
    first = int.from_bytes(operand[:4], "little")
    if isa == "x86_64":
        return f"(BitVec.ofNat 32 {first:#x}).toInt"
    if isa == "arm64":
        return f"4 * ((BitVec.ofNat 32 {first:#x}).truncate 26).toInt"
    second = int.from_bytes(operand[4:], "little")
    return (f"4096 * (((BitVec.ofNat 32 {first:#x}) >>> (12 : Nat)).truncate 20).toInt"
            f" + (((BitVec.ofNat 32 {second:#x}) >>> (20 : Nat)).truncate 12).toInt")


def placement_receipt(isa, reports):
    lean_isa = {"x86_64": "X86_64", "arm64": "ARM64", "riscv64": "RISCV64"}[isa]
    module = f"LanternProofs.{lean_isa}.{LEAF}"
    namespace = f"Lantern.Proofs.{lean_isa}.{LEAF}"
    lines = [
        f"import {module}.Placement",
        "",
        "/- Each application profile supplies an actual linked call and ABI return witness.",
        "   The binding report additionally checks all call sites and their frame instructions. -/",
        f"open {namespace}",
        "",
    ]
    for report in reports:
        if not report["binary"].startswith("lantern-"):
            continue
        for row in report["bindings"]:
            sample = row["calls"][0]
            entry = row["entry"] + row["bias"]
            resume = sample["resume"] + row["bias"]
            site = sample["site"] + row["bias"]
            operand = bytes.fromhex(sample["operand"])
            displacement = signed_expression(isa, operand)
            origin = resume if isa == "x86_64" else site
            lines.extend([
                f"-- {report['binary']}, {row['profile']}, {sample['caller']}",
                f"example : PlacementWitness {entry:#x} {resume:#x} :=",
                f"  nonVacuityAt {entry:#x} {resume:#x} (by decide)",
                f"example : ({origin:#x} : Int) + ({displacement}) = {entry:#x} := by decide",
                f"example : ({site:#x} : Nat) + {CALL_BYTES[isa]} = {resume:#x} := by decide",
                "",
            ])
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--build", type=Path, default=ac.ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--report", required=True, type=Path)
    parser.add_argument("--bodies", type=Path)
    parser.add_argument("--apps-only", action="store_true")
    parser.add_argument("--placement-proof", type=Path)
    args = parser.parse_args()
    directory = args.build / args.target
    reports = list(check_target(directory, args.target, args.nm, args.apps_only))
    for report in reports:
        path = directory / report["binary"]
        preset = report["preset"]
        if args.bodies and path.name.startswith("lantern-"):
            args.bodies.mkdir(parents=True, exist_ok=True)
            raw = path.read_bytes()
            read = mapped_reader(raw, report["mappings"], path)
            for binding in report["bindings"]:
                out = args.bodies / f"node-store-slot-{preset}-{binding['profile']}.bin"
                out.write_bytes(read(binding["entry"], binding["size"]))
    args.report.write_text(json.dumps(reports, indent=2) + "\n", encoding="utf-8")
    if args.placement_proof:
        args.placement_proof.write_text(placement_receipt(args.target.split("-", 1)[1], reports), encoding="utf-8")
    calls = sum(len(profile["calls"]) for row in reports for profile in row["bindings"])
    print(f"{args.target}: {calls} node slot transfers checked in {len(reports)} linked products")


if __name__ == "__main__":
    main()
