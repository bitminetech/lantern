#!/usr/bin/env python3
"""Bind the Node fork leaf, arguments, result and return to the executable mappings."""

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
from check_app_fork_linked import model_bytes
from check_get_seed_linked import function_image, profiles, sign_extend, signed_call
from check_metrics_observe_linked import mapped_reader
from check_node_store_slot_linked import (
    CALL_BYTES, TARGETS, arm_stack, decoded_calls, locate, rv_load, rv_stack_address,
    rv_store, signed_expression, u16, u32, x86_stack,
)
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses
from node_fork_callers import CALL_COUNTS, CALLERS, FRAME_COLUMN, LOCAL_BYTES

LEAF = "lantern_node_fork"
ANCHOR = "lantern_node_sig_input"
CONFIG_OFFSET = 728


@cache
def model_image(target, preset):
    image = function_image(target, preset, None, LEAF)
    ac.require(image == function_image(target, preset, None, "lantern_app_fork"),
               f"{target}/{preset}: Node and proved App object encodings or relocations differ")
    return model_bytes(target, preset)


def fork_caller_abi(isa, raw, name):
    """Validate the audited stack frame, then construct its required call window."""
    # reconstruct_due reserves 64 more bytes after NODE_FORK_LOCALS for
    # its 48-byte reconstruction query, output word and alignment padding.
    local_tail = LOCAL_BYTES[isa] + (64 if name == "lantern_node_reconstruct_due" else 0)
    if isa == "x86_64":
        pushes = bytes.fromhex("53554154415541564157")
        begin = len(pushes) if raw.startswith(pushes) else 0
        sub = raw[begin:begin + 3]
        ac.require(sub in (b"\x48\x83\xec", b"\x48\x81\xec"), f"{name}: invalid fixed frame")
        width = 1 if sub[1] == 0x83 else 4
        end = begin + 3 + width
        allocation = int.from_bytes(raw[begin + 3:end], "little", signed=True)
        slot = allocation - 8 - local_tail
        fixed_frame = allocation + (48 if begin else 0)
        before = x86_stack(0x89, 7, slot) + x86_stack(0x8d, 7, slot) + x86_stack(0x8d, 2, slot + 8)
        clear = x86_stack(0xc7, 0, slot + 8) + bytes(4)
        after = bytes.fromhex("4885c074") + bytes([len(clear)]) + clear
        after += x86_stack(0x8b, 0, slot + 8) + x86_stack(0x8b, 7, slot)
    elif isa == "arm64":
        frame, move_fp = struct.unpack_from("<II", raw)
        ac.require(frame & 0xffc07fff == 0xa9807bfd and move_fp == 0x910003fd,
                   f"{name}: invalid frame-chain save")
        allocation = -8 * sign_extend((frame >> 15) & 0x7f, 7)
        slot = allocation - local_tail
        fixed_frame = allocation
        end = 8
        before = arm_stack(0xf9000000, 0, slot) + arm_stack(0xf9000000, 2, slot + 16)
        before += u32(0x910003e0 | slot << 10) + u32(0x910003e2 | (slot + 8) << 10)
        after = u32(0xb4000040) + arm_stack(0xf9000000, 31, slot + 8)
        after += arm_stack(0xf9400000, 0, slot + 8) + arm_stack(0xf9400000, 2, slot + 16)
    else:
        first, = struct.unpack_from("<H", raw)
        if first & 3 != 3:
            ac.require(first & 0xef83 == 0x6101, f"{name}: expected c.addi16sp")
            sub_size = 2
            immediate = (((first >> 12) & 1) << 9 | ((first >> 6) & 1) << 4 |
                         ((first >> 5) & 1) << 6 | ((first >> 3) & 3) << 7 |
                         ((first >> 2) & 1) << 5)
            allocation = -sign_extend(immediate, 10)
        else:
            word, = struct.unpack_from("<I", raw)
            ac.require(word & 0xfffff == 0x10113, f"{name}: expected addi sp,sp")
            sub_size = 4
            allocation = -sign_extend(word >> 20, 12)
        candidates = [allocation - saved for saved in (16, 96)
                      if allocation >= saved + local_tail
                      and raw[sub_size:].startswith(rv_store(1, allocation - saved))]
        ac.require(len(candidates) == 1, f"{name}: return register save differs from frame")
        locals_end, = candidates
        slot = locals_end - local_tail
        fixed_frame = allocation
        end = sub_size + len(rv_store(1, locals_end))
        before = rv_store(10, slot) + rv_store(12, slot + 16)
        before += rv_stack_address(slot, 10) + rv_stack_address(slot + 8, 12)
        clear = rv_store(0, slot + 8)
        after = u16(0xc111 if len(clear) == 2 else 0xc119) + clear
        after += rv_load(10, slot + 8) + rv_load(12, slot + 16)
    ac.require((slot, fixed_frame) == CALLERS[name][FRAME_COLUMN[isa]] and slot % 16 == 0,
               f"{name}: fixed fork slot or saved frame differs")
    return raw[:end], slot, before, after


def schedule_argument(isa, before, caller):
    """Bind the last schedule operation and its portable Config-prefix offset."""
    if isa == "x86_64":
        candidates = (bytes.fromhex(op) + u32(CONFIG_OFFSET)
                      for op in ("488db3", "488db5", "488db1", "4881c6"))
        direct = (bytes.fromhex("4889ee"),)
    elif isa == "arm64":
        candidates = (u32(0x91000001 | CONFIG_OFFSET << 10 | reg << 5)
                      for reg in (19, 24, 1))
        direct = (u32(0xaa1403e1),)
    else:
        candidates = (u32(0x00000593 | CONFIG_OFFSET << 20 | reg << 15)
                      for reg in (9, 11, 18, 13))
        direct = (u16(0x85ca),)
    if caller in ("lantern_node_init", "lantern_lc_add_block"):
        candidates = (*candidates, *direct)
    matches = [candidate for candidate in candidates if before.endswith(candidate)]
    ac.require(len(matches) == 1, f"{caller}: unexpected Config prefix construction")
    return matches[0]


@cache
def caller_geometry(directory, target, preset, prefix):
    os_name, isa = target.split("-", 1)
    obj = archive_object(directory, preset, prefix, "common", os_name, isa)
    scalar = archive_object(directory, preset, "", "common", os_name, isa)
    anchor = obj.text_labels[prefix + ANCHOR]
    leaf = obj.functions[LEAF].offset
    callable_relocs = {"rel32", "call", "R_RISCV_CALL", "R_RISCV_CALL_PLT"}
    callers = {}
    all_sites = []
    function_offsets = sorted({
        offset for label, offset in obj.text_labels.items() if label.startswith(("lantern_", "lx_lantern_"))
    })
    for name, count in CALL_COUNTS.items():
        label = prefix + name if prefix + name in obj.text_labels else name
        start = obj.text_labels[label]
        size = obj.functions[label].size if label in obj.functions else scalar.functions[name].size
        # COFF function records may skip accelerated names. Bound the slice
        # by the next named entry even when its unwind name was shortened.
        next_entry = next((offset for offset in function_offsets if offset > start), len(obj.text))
        size = min(size, next_entry - start)
        raw = ac.chunk(obj.text, start, size)
        prologue, slot, before, after = fork_caller_abi(isa, raw, name)
        sites = locate(raw, before, 1)
        ac.require(len(sites) == count, f"{target}/{preset}/{prefix}{name}: expected {count} setups, got {sites}")
        relocated = [
            r.offset - start - (isa == "x86_64") for r in obj.relocations
            if start <= r.offset < start + size and r.target.removeprefix("_") in (LEAF, prefix + LEAF)
            and ac._canonical_reloc_kind(isa, r.kind) in callable_relocs
        ]
        ac.require(sorted(set(decoded_calls(isa, raw, start, leaf) + relocated)) == sites,
                   f"{name}: archive-local transfers differ")
        schedule = [schedule_argument(isa, raw[:site - len(before)], name) for site in sites]
        callers[name] = start - anchor, size, prologue, slot, before, after, sites, schedule
        all_sites.extend(start + site for site in sites)
    relocated = [
        r.offset - (isa == "x86_64") for r in obj.relocations
        if r.target.removeprefix("_") in (LEAF, prefix + LEAF)
        and ac._canonical_reloc_kind(isa, r.kind) in callable_relocs
    ]
    ac.require(sorted(set(decoded_calls(isa, obj.text, 0, leaf) + relocated)) == sorted(all_sites),
               f"{target}/{preset}/{prefix}: unbound direct fork invocation in common object")
    return leaf - anchor, callers


def bind(binary, target, preset, accelerated, nm):
    os_name, isa = target.split("-", 1)
    raw = binary.read_bytes()
    segments = tuple(executable_mappings(raw, os_name, isa))
    read = mapped_reader(raw, segments, binary)
    symbols = symbol_addresses(binary, nm)
    expected = model_image(target, preset)
    prefixes = ("", "lx_") if isa != "riscv64" and binary.name.startswith("lantern-") else ("",)

    def named(name):
        found = symbols.get(name, set())
        ac.require(len(found) == 1, f"{binary}: expected one {name}")
        return next(iter(found))

    bindings = []
    for prefix in prefixes:
        relative_leaf, geometry = caller_geometry(binary.parent, target, preset, prefix)
        anchor = named(prefix + ANCHOR)
        leaf = named(LEAF) if isa == "riscv64" else anchor + relative_leaf
        ac.require(read(leaf, len(expected)) == expected, f"{binary}: {prefix}node fork bytes differ")
        bias = 0
        if isa == "riscv64":
            bias = 0 if leaf >= 0x80000000 else 0x80000000
            ac.require(0x80000000 <= leaf + bias <= 0x81000000 - 52,
                       f"{binary}: Node fork entry outside Sail placement")
        elif isa == "x86_64":
            ac.require(0x4000 <= leaf <= 2**47 - 39, f"{binary}: noncanonical Node fork entry")
        alignment = {"x86_64": 1, "arm64": 4, "riscv64": 2}[isa]
        ac.require(leaf % alignment == 0, f"{binary}: unaligned Node fork entry")
        calls = []
        for name, (delta, size, prologue, slot, before, after, sites, schedule_args) in geometry.items():
            caller = named(name) if isa == "riscv64" else anchor + delta
            named_caller = symbols.get(prefix + name, set())
            if named_caller:
                ac.require(caller in named_caller, f"{binary}: unexpected {prefix}{name} entry")
            body = read(caller, size)
            ac.require(body.startswith(prologue), f"{binary}: {prefix}{name} frame bytes differ")
            ac.require(decoded_calls(isa, body, caller, leaf) == sites,
                       f"{binary}: {prefix}{name} transfers differ")
            for offset, schedule in zip(sites, schedule_args):
                site = caller + offset
                resume = site + CALL_BYTES[isa]
                ac.require(site % alignment == 0 and resume % alignment == 0 and
                           (isa != "x86_64" or resume < 2**47) and
                           (isa != "riscv64" or 0x80000000 <= site + bias < resume + bias <= 0x100000000),
                           f"{binary}: {prefix}{name} call and resume mapping differ from the ABI")
                destination, displacement, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                ac.require(destination == leaf and (isa != "riscv64" or (site + displacement) % 2 == 0),
                           f"{binary}: {prefix}{name} transfer at {site:#x} reaches a different entry")
                setup = schedule + before
                ac.require(read(site - len(setup), len(setup)) == setup and read(resume, len(after)) == after,
                           f"{binary}: {prefix}{name} pointer setup, status or result differs at {site:#x}")
                calls.append(dict(caller=name, entry=caller, site=site, resume=resume,
                                  slot_offset=slot, output_offset=slot + 8, displacement=displacement,
                                  operand=operand.hex()))
        bindings.append(dict(profile="lx" if prefix or accelerated else "scalar", entry=leaf, bias=bias,
                             size=len(expected), sha256=hashlib.sha256(expected).hexdigest(), calls=calls))
    if os_name != "macos":
        ac.require({binding["entry"] for binding in bindings} == symbols.get(LEAF, set()),
                   f"{binary}: unbound fork leaf entry")
    return dict(binary=binary.name, file_sha256=hashlib.sha256(raw).hexdigest(), target=target,
                preset=preset, mappings=segments, bindings=bindings)


def check_target(directory, target, nm="llvm-nm", apps_only=False):
    for path, preset, accelerated in profiles(directory, target):
        if not apps_only or path.name.startswith("lantern-"):
            yield bind(path, target, preset, accelerated, nm)


def placement_receipt(isa, reports):
    lean_isa = {"x86_64": "X86_64", "arm64": "ARM64", "riscv64": "RISCV64"}[isa]
    lines = [f"import LanternProofs.{lean_isa}.{LEAF}.Placement",
             "", f"open Lantern.Proofs.{lean_isa}.{LEAF}", ""]
    for report in reports:
        if not report["binary"].startswith("lantern-"):
            continue
        preset = report["preset"]
        for profile in report["bindings"]:
            leaf = profile["entry"] + profile["bias"]
            for call in profile["calls"]:
                resume = call["resume"] + profile["bias"]
                site = call["site"] + profile["bias"]
                expression = signed_expression(isa, bytes.fromhex(call["operand"]))
                origin = resume if isa == "x86_64" else site
                lines.extend([f"-- {report['binary']}, {profile['profile']}, {call['caller']}",
                              f"example : PlacementWitness .{preset} {leaf:#x} {resume:#x} :=",
                              f"  nonVacuityAt .{preset} {leaf:#x} {resume:#x} (by decide)",
                              f"example : ({origin:#x} : Int) + ({expression}) = {leaf:#x} := by decide",
                              f"example : ({site:#x} : Nat) + {CALL_BYTES[isa]} = {resume:#x} := by decide",
                              ""])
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
        if args.bodies and report["binary"].startswith("lantern-"):
            path = directory / report["binary"]
            args.bodies.mkdir(parents=True, exist_ok=True)
            read = mapped_reader(path.read_bytes(), report["mappings"], path)
            for binding in report["bindings"]:
                leaf = read(binding["entry"], binding["size"])
                out = args.bodies / f"node-fork-{report['preset']}-{binding['profile']}.bin"
                out.write_bytes(leaf)
    args.report.write_text(json.dumps(reports, indent=2) + "\n", encoding="utf-8")
    if args.placement_proof:
        args.placement_proof.write_text(placement_receipt(args.target.split("-", 1)[1], reports), encoding="utf-8")
    bindings = [profile for row in reports for profile in row["bindings"]]
    print(f"{args.target}: {len(reports)} binaries, {len(bindings)} fork placements, "
          f"{sum(len(profile['calls']) for profile in bindings)} bound calls")


if __name__ == "__main__":
    try:
        main()
    except ac.ArtifactError as exc:
        sys.exit(str(exc))
