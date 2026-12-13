#!/usr/bin/env python3
"""Bind the zero-deltas helper, its zero call, and its direct callers in each image."""
import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

import artifact_common as ac
from check_deposit_tree_root_linked import relocation_disp, signed
from check_sha256_short_linked import symbol_addresses
from check_zero_linked import TARGETS, bind_body as bind_zero, branch, executable_mappings
from check_zero_linked import modeled_image as zero_image
from check_active_validator_indices_link import expected_variant
from check_get_seed_linked import profiles

HELPER = "lantern_zero_deltas"
ZERO = "lantern_zero"
ANCHOR = "process_epoch"
PHASE0_CALLERS = (
    "get_attestation_component_deltas", "get_inclusion_delay_deltas",
    "get_inactivity_penalty_deltas", "get_attestation_deltas",
)
LATER_CALLERS = ("get_flag_index_deltas", "get_inactivity_penalty_deltas")


def payload(pieces, entry):
    base = min(address for address, _ in pieces)
    extent = max(address + len(body) - base for address, body in pieces)
    image = bytearray(extent)
    for address, body in pieces:
        offset = address - base
        image[offset:offset + len(body)] = body
    return struct.pack("<Q", entry - base) + image


def within_target(isa, kind, data, offset):
    if isa == "riscv64" and kind != "R_RISCV_CALL_PLT":
        return branch(isa, kind, data, offset)
    return relocation_disp(isa, kind, data, offset)


def compare(isa, start, zero, code, image, relocations):
    actual = bytearray(code)
    expected = bytearray(image)
    calls = []
    for offset, target, kind in relocations:
        displacement, bits, size = within_target(isa, kind, actual, offset)
        _, expected_bits, expected_size = within_target(isa, kind, expected, offset)
        ac.require(bits == expected_bits and size == expected_size, "changed transfer instruction")
        destination = start + offset + displacement
        if target == ZERO:
            ac.require(destination == zero, f"CALL at {start + offset:#x} misses its fork's {ZERO}")
            calls.append(dict(site=start + offset - (isa == "x86_64"), target=destination,
                              displacement=displacement, field=code[offset:offset + size].hex()))
        else:
            ac.require(target.startswith(".local+") and destination == start + int(target[7:], 16),
                       f"wrong local transfer at {start + offset:#x}")
        actual[offset:offset + size] = bits.to_bytes(size, "little")
        expected[offset:offset + size] = expected_bits.to_bytes(size, "little")
    ac.require(len(calls) == 1 and actual == expected, f"unmodeled bytes at {start:#x}")
    return calls[0]


def call_sites(obj, start, size, helper):
    """Locate actual CALL/BL instructions established by their opcode and ABI setup."""
    data = obj.text
    isa = obj.isa
    candidates = [(r.offset, ac._canonical_reloc_kind(isa, r.kind))
                  for r in obj.relocations if start <= r.offset < start + size and r.target == HELPER
                  and r.kind != "R_RISCV_RELAX"]
    if not candidates and isa == "arm64":
        for site in range(start, start + size, 4):
            word, = struct.unpack_from("<I", data, site)
            if word >> 26 == 0x25:
                displacement, _, _ = relocation_disp(isa, "call", data, site)
                if site + displacement == helper:
                    candidates.append((site, "call"))
    if not candidates and isa == "x86_64":
        # One LEA from the aligned BeaconState validator count, one MOV to RSI,
        # and an immediate CALL. Fixed caller setup pins the CALL boundary.
        for p in range(start, start + size - 18):
            if (data[p:p + 3] == b"\x48\x8d\xbb" and data[p + 7:p + 9] == b"\x4c\x89"
                    and data[p + 9] in (0xe6, 0xee, 0xf6) and data[p + 10] == 0xE8
                    and data[p + 15:p + 18] == b"\x48\x85\xc0"):
                field = p + 11
                displacement, _, _ = relocation_disp(isa, "rel32", data, field)
                if field + displacement == helper:
                    candidates.append((field, "rel32"))
    ac.require(len(candidates) == 2, f"{obj.os_name}-{isa} caller at {start:#x}: expected two calls to {HELPER}")
    return sorted(candidates)


def status_branch(isa, data):
    if isa == "x86_64":
        ac.require(data[:3] == bytes.fromhex("4885c0"), "expected test of full RAX status")
        if data[3] == 0x75:
            return 5 + int.from_bytes(data[4:5], "little", signed=True), 5
        ac.require(data[3:5] == bytes.fromhex("0f85"), "expected branch on nonzero RAX")
        return 9 + int.from_bytes(data[5:9], "little", signed=True), 9
    if isa == "arm64":
        word, = struct.unpack_from("<I", data)
        ac.require(word & 0xFF00001F == 0xB5000000, "expected CBNZ X0")
        return signed(word >> 5 & 0x7FFFF, 19) << 2, 4
    half = int.from_bytes(data[:2], "little")
    if half & 3 != 3:
        offset, fixed, size = branch(isa, "R_RISCV_RVC_BRANCH", data, 0)
        ac.require(fixed == 0xE101, "expected C.BNEZ A0")
        return offset, size
    offset, fixed, size = relocation_disp(isa, "R_RISCV_BRANCH", data, 0)
    ac.require(fixed == 0x00051063, "expected BNE A0, ZERO")
    return offset, size


def status_offset(isa, call_field):
    return call_field + (8 if isa == "riscv64" else 4)


def archive_status_target(obj, call_field):
    site = status_offset(obj.isa, call_field)
    displacement, _ = status_branch(obj.isa, obj.text[site:site + 9])
    relocations = [r for r in obj.relocations if r.offset == site]
    if not relocations:
        return site + displacement
    ac.require(obj.isa == "riscv64" and len(relocations) == 1, "unexpected status-branch relocation")
    [reloc] = relocations
    ac.require(reloc.kind in {"R_RISCV_BRANCH", "R_RISCV_RVC_BRANCH"},
               f"unexpected status-branch relocation {reloc.kind}")
    return obj.text_labels[reloc.target] + reloc.addend


@cache
def archive_members(directory, os_name, isa, preset, variant):
    path = directory / f"liblantern-{preset}{variant}.a"
    archive = ac.parse_archive(path.read_bytes())
    result = []
    for fork in ac.FORKS:
        obj = ac.parse_object(archive[f"{fork}.o"], os_name, isa)
        image, relocations = expected_variant(isa, HELPER, os_name, preset, fork)
        source = ac.normalize_slice(obj, HELPER, relocations, len(image))
        ac.require(source.bytes == image and source.relocations == relocations,
                   f"{path}({fork}.o): helper differs from the registered image")
        helper = obj.functions[HELPER].offset
        callee = obj.functions[ZERO].offset
        anchor_name = f"{'lx_' if variant else ''}lantern_{fork}_{ANCHOR}"
        anchor = (obj.functions[anchor_name].offset if isa == "riscv64" else obj.text_labels[anchor_name])
        ac.require(anchor == obj.functions[f"lantern_{ANCHOR}"].offset,
                   f"{path}({fork}.o): unexpected {anchor_name} alias")
        callers = []
        for name in PHASE0_CALLERS if fork == "phase0" else LATER_CALLERS:
            caller_name = f"{'lx_' if variant else ''}lantern_{fork}_{name}"
            caller = obj.functions[f"lantern_{name}"]
            caller_alias = (obj.functions[caller_name].offset if isa == "riscv64" else obj.text_labels[caller_name])
            ac.require(caller.offset == caller_alias,
                       f"{path}({fork}.o): unexpected {caller_name} alias")
            sites = call_sites(obj, caller.offset, caller.size, helper)
            destinations = {archive_status_target(obj, site) for site, _ in sites}
            ac.require(len(destinations) == 1, f"{caller_name}: status branches leave by different paths")
            [failure] = destinations
            ac.require(sites[-1][0] < failure < caller.offset + caller.size,
                       f"{caller_name}: nonzero status must branch to the caller epilogue")
            for site, kind in sites:
                callers.append((caller_name, site - caller.offset, kind, failure - caller.offset))
        result.append((fork, anchor_name, helper - anchor, callee - anchor,
                       image, relocations, callers))
    return result


def bind_product(path, os_name, isa, preset, members, nm):
    data = path.read_bytes()
    mappings = list(executable_mappings(data, os_name, isa))
    names = symbol_addresses(path, nm)
    zimage, zrelocations = zero_image(isa, os_name, preset)

    def file_offset(address, size):
        found = [offset + address - start for start, extent, offset in mappings
                 if start <= address and address + size <= start + extent]
        ac.require(len(found) == 1, f"{path}: missing unique executable extent at {address:#x}")
        return found[0]

    def read(address, size):
        return ac.chunk(data, file_offset(address, size), size)

    bindings = []
    first_fixture = None
    linked_entries = set()
    local_symbols = names.get(HELPER, set())
    zero_symbols = names.get(ZERO, set())
    for fork, anchor, helper_delta, zero_delta, image, relocations, callers in members:
        addresses = names.get(anchor, set())
        ac.require(len(addresses) == 1, f"{path}: missing unique {anchor}")
        base = next(iter(addresses))
        direct = []
        entries = set()
        for caller, relative, kind, failure in callers:
            locations = names.get(caller, set())
            ac.require(len(locations) == 1, f"{path}: missing unique {caller}")
            caller_entry = next(iter(locations))
            field = caller_entry + relative
            if isa == "x86_64":
                raw = read(field - 1, 5)
                displacement, _, _ = within_target(isa, kind, raw, 1)
            else:
                raw = read(field, 8 if isa == "riscv64" else 4)
                displacement, _, _ = within_target(isa, kind, raw, 0)
            destination = field + displacement
            entries.add(destination)
            guard = status_offset(isa, field)
            guard_bytes = read(guard, 9 if isa == "x86_64" else 4)
            guard_delta, guard_size = status_branch(isa, guard_bytes)
            ac.require(guard + guard_delta == caller_entry + failure,
                       f"{path}: {caller} linked status branch at {guard:#x} misses its epilogue")
            direct.append(dict(caller=caller, site=field - (isa == "x86_64"), bytes=raw.hex(), target=destination,
                               status_guard=dict(site=guard, bytes=guard_bytes[:guard_size].hex(),
                                                 target=guard + guard_delta)))
        ac.require(len(entries) == 1, f"{path}: diverging transfers to {HELPER}")
        entry = entries.pop()
        ac.require(isa == "riscv64" or entry == base + helper_delta, f"{path}: inconsistent fork placement")
        body = read(entry, len(image))
        [(offset, _, kind)] = [r for r in relocations if r[1] == ZERO]
        displacement, _, _ = within_target(isa, kind, body, offset)
        zero = entry + offset + displacement
        ac.require(isa == "riscv64" or zero == base + zero_delta, f"{path}: inconsistent zero placement")
        ac.require(entry not in linked_entries and (not local_symbols or entry in local_symbols)
                   and (not zero_symbols or zero in zero_symbols), f"{path}: inconsistent local symbols")
        linked_entries.add(entry)
        zbody = read(zero, len(zimage))
        call = compare(isa, entry, zero, body, image, relocations)
        callee_branches = bind_zero(isa, zimage, zrelocations, zbody, zero)
        placement = {}
        if isa == "riscv64":
            bias = 0 if min(entry, zero) >= 0x80000000 else 0x80000000
            ac.require(entry % 2 == zero % 2 == 0, "unaligned linked RV64 code")
            ac.require(min(entry, zero) + bias >= 0x80000000
                       and max(entry + len(body), zero + len(zbody)) + bias <= 0x100000000,
                       "linked code cannot be mapped to Sail RAM")
            placement = dict(sail_bias=bias, sail_entry=entry + bias, sail_zero=zero + bias)
        elif isa == "x86_64":
            ac.require(max(entry + len(body), zero + len(zbody)) <= 2**47, "noncanonical linked code")
        else:
            ac.require(entry % 4 == zero % 4 == 0, "unaligned linked code")
        bindings.append(dict(fork=fork, entry=entry, bytes=body.hex(), file_offset=file_offset(entry, len(body)),
                             call=call, zero=dict(entry=zero, bytes=zbody.hex(), branches=callee_branches),
                             direct_callers=direct, **placement))
        if first_fixture is None:
            first_fixture = payload(((entry, body), (zero, zbody)), entry)
    ac.require(not local_symbols or local_symbols == linked_entries, f"{path}: unbound {HELPER} instances")
    return dict(path=str(path), target=f"{os_name}-{isa}", preset=preset, executable_mappings=mappings,
                sha256=hashlib.sha256(data).hexdigest(), bindings=bindings), first_fixture


def write_placements(path, isa, records):
    namespace = {"x86_64": "X86_64", "arm64": "ARM64", "riscv64": "RISCV64"}[isa]
    scope = f"Lantern.Proofs.{namespace}.{HELPER}"
    module = "Linked" if isa == "riscv64" else "Execution"
    lines = [f"import LanternProofs.{namespace}.{HELPER}.{module}", "",
             f"open {scope}", "", "set_option maxRecDepth 8192", ""]
    unique = {}
    for record in records:
        for binding in record["bindings"]:
            key = (binding["entry"], binding["zero"]["entry"])
            old = unique.setdefault(key, binding)
            ac.require(old["bytes"] == binding["bytes"] and old["zero"]["bytes"] == binding["zero"]["bytes"],
                       "inconsistent image for one linked placement")

    def lean_bytes(body):
        return "[" + ", ".join(f"0x{byte:02x}" for byte in body) + "]"

    def lean_words(body):
        return "[" + ", ".join(f"0x{word:08x}#32" for (word,) in struct.iter_unpack("<I", body)) + "]"

    for (entry, callee), binding in unique.items():
        code = bytes.fromhex(binding["bytes"])
        zero = bytes.fromhex(binding["zero"]["bytes"])
        base, dst = f"0x{entry:x}#64", f"0x{callee:x}#64"
        if isa == "x86_64":
            displacement, = struct.unpack_from("<i", code, 63)
            disp = f"0x{displacement % (2**64):x}#64"
            conditions = [
                f"{base} + 67#64 + {disp} = {dst}",
                f"(({disp}).setWidth 32).signExtend 64 = {disp}",
                f"(linkedBytes {disp}).data.toList = {lean_bytes(code)}",
                f"zBytes.data.toList = {lean_bytes(zero)}",
            ]
        elif isa == "arm64":
            call, = struct.unpack_from("<I", code, 64)
            imm = f"0x{call & 0x3ffffff:x}#26"
            conditions = [
                f"callImm {base} {dst} = {imm}",
                f"{base} + 64#64 + (({imm}).signExtend 64 <<< 2) = {dst}",
                f"(linkedWords {imm}).toList = {lean_words(code)}",
                f"calleeWords.toList = {lean_words(zero)}",
            ]
        else:
            upper, lower = struct.unpack_from("<II", code, 40)
            hi, lo = f"0x{upper >> 12:x}#20", f"0x{lower >> 20:x}#12"
            biased_entry = f"0x{binding['sail_entry']:x}#64"
            biased_callee = f"0x{binding['sail_zero']:x}#64"
            conditions = [
                f"Placed {biased_entry} {biased_callee} {hi} {lo}",
                f"linkedBody {hi} {lo} = {lean_bytes(code)}",
                f"calleeBody = {lean_bytes(zero)}",
            ]
        proof = "unfold Placed; decide" if isa == "riscv64" else "decide"
        lines.append("example : " + " ∧\n    ".join(conditions) + f" := by {proof}\n")
    path.write_text("\n".join(lines), encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--directory", type=Path)
    parser.add_argument("--bodies", type=Path)
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--placement-proof", type=Path)
    args = parser.parse_args()
    os_name, isa = args.target.split("-", 1)
    directory = args.directory or ac.ROOT / "build" / args.target
    samples = {}
    records = []
    for path, preset, _ in profiles(directory, args.target):
        members = archive_members(directory, os_name, isa, preset, "")
        if path.name.startswith("lantern-") and isa != "riscv64":
            members = members + archive_members(directory, os_name, isa, preset, "-lx")
        record, sample = bind_product(path, os_name, isa, preset, members, args.nm)
        print(json.dumps(record))
        records.append(record)
        samples.setdefault(preset, sample)
    if args.placement_proof:
        write_placements(args.placement_proof, isa, records)
    if args.bodies:
        args.bodies.mkdir(parents=True, exist_ok=True)
        for preset, sample in samples.items():
            (args.bodies / f"zero-deltas-{preset}.bin").write_bytes(sample)


if __name__ == "__main__":
    main()
