#!/usr/bin/env python3
"""Bind Bellatrix merge-complete code and all direct transfers in executable mappings."""

import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_active_validator_indices_link import executable_mappings, expected_variant
from check_all_zero_linked import call_targets, linked_body as linked_leaf
from check_deposit_tree_root_linked import relocation_disp, signed
from check_get_seed_linked import profiles
from check_sha256_short_linked import symbol_addresses


NAME = "is_merge_transition_complete"
SYMBOL = "lantern_" + NAME
LEAF = "lantern_all_zero"
LEAF_DISTANCE = {"x86_64": 32, "arm64": 64, "riscv64": 64}
CALLERS = (
    ("is_merge_transition_block", "is_execution_enabled"),
    ("is_execution_enabled", "process_execution_payload"),
    ("process_execution_payload", "process_voluntary_exit"),
)
LEAN_ISA = {"x86_64": "X86_64", "arm64": "ARM64", "riscv64": "RISCV64"}
TARGETS = [f"{os_name}-{isa}" for isa, oses in ac.OSES.items() for os_name in oses]


@cache
def source_image(isa, os_name, preset):
    return expected_variant(isa, SYMBOL, os_name, preset, "bellatrix")


def operand(isa, kind, code, offset):
    if isa == "riscv64" and kind == "R_RISCV_RVC_BRANCH":
        halfword, = struct.unpack_from("<H", code, offset)
        ac.require(halfword & 0xE003 in (0xC001, 0xE001), "expected conditional RV64 C.B*Z")
        immediate = ((halfword >> 12 & 1) << 8 | (halfword >> 5 & 3) << 6
                     | (halfword >> 2 & 1) << 5 | (halfword >> 10 & 3) << 3
                     | (halfword >> 3 & 3) << 1)
        return signed(immediate, 9), halfword & 0xE383, 2
    return relocation_disp(isa, kind, code, offset)


def linked_wrapper(isa, os_name, preset, entry, leaf, read):
    image, relocations = source_image(isa, os_name, preset)
    code = read(entry, len(image))
    resolved = bytearray(code)
    normalized = bytearray(image)
    calls = []
    branches = []
    for offset, target, kind in relocations:
        displacement, actual, length = operand(isa, kind, code, offset)
        _, expected, _ = operand(isa, kind, image, offset)
        local = target.startswith(".local+")
        wanted = entry + int(target.split("+", 1)[1], 16) if local else leaf
        ac.require(local or target == LEAF, f"{SYMBOL}: unexpected target {target}")
        destination = entry + offset + displacement
        ac.require(destination == wanted, f"{SYMBOL}+{offset:#x}: expected {wanted:#x}, got {destination:#x}")
        ac.require(local or isa != "riscv64" or destination % 2 == 0, "RV64 JALR clears target bit")
        resolved[offset:offset + length] = actual.to_bytes(length, "little")
        normalized[offset:offset + length] = expected.to_bytes(length, "little")
        adjustment = int(isa == "x86_64")
        site = entry + offset - adjustment
        transfer = dict(site=site, target=destination, displacement=destination - site,
                        instruction_bytes=code[offset - adjustment:offset + length].hex())
        if local:
            branches.append(transfer)
        else:
            transfer["return_address"] = entry + offset + length
            calls.append(transfer)
    ac.require(resolved == normalized and len(calls) == 4,
               f"{SYMBOL}: linked bytes or call count differ from {isa}/{preset} model")
    return code, calls, branches


def bind_product(path, target, preset, nm, objdump, required):
    os_name, isa = target.split("-", 1)
    symbols = symbol_addresses(path, nm)
    prefixes = [prefix for prefix in ("lantern_bellatrix_", "lx_lantern_bellatrix_")
                if prefix + NAME in symbols]
    if not prefixes and not required:
        return None
    ac.require(prefixes, f"{path}: required Bellatrix function missing")
    data = path.read_bytes()
    mappings = list(executable_mappings(data, os_name, isa))

    def file_offset(address, size):
        offsets = [offset + address - start for start, length, offset in mappings
                   if start <= address and address + size <= start + length]
        ac.require(len(offsets) == 1, f"{path}: expected one RX mapping at {address:#x}+{size:#x}")
        return offsets[0]

    def read(address, size):
        return ac.chunk(data, file_offset(address, size), size)

    def address(name):
        entries = symbols.get(name, set())
        ac.require(len(entries) == 1, f"{path}: missing or ambiguous {name}")
        return next(iter(entries))

    bindings = []
    for prefix in prefixes:
        entry = address(prefix + NAME)
        leaf = entry - LEAF_DISTANCE[isa]
        # Apple ld omits the object-local symbol. The proved placement and all
        # four decoded calls identify it independently of the symbol table.
        if os_name != "macos":
            ac.require(leaf in symbols.get(LEAF, set()), f"{path}: missing all-zero local entry at {leaf:#x}")
        code, calls, branches = linked_wrapper(isa, os_name, preset, entry, leaf, read)
        leaf_code, leaf_branches = linked_leaf(isa, os_name, preset, leaf, read)
        # Sail fetches four bytes at a four-byte-aligned compressed return.
        lookahead = 2 if isa == "riscv64" and len(code) % 4 == 2 else 0
        body = read(leaf, entry + len(code) + lookahead - leaf)
        ac.require(file_offset(leaf, len(body)) == file_offset(leaf, len(leaf_code)),
                   f"{path}: non-contiguous executable mapping")
        caller_transfers = []
        for caller, boundary in CALLERS:
            begin, end = address(prefix + caller), address(prefix + boundary)
            transfers = [(site, dest, ins) for site, dest, ins in call_targets(path, isa, begin, end, read, objdump)
                         if dest == entry]
            if caller in ("is_merge_transition_block", "is_execution_enabled"):
                ac.require(not transfers, f"{path}: unexpected call from the inlined {prefix + caller}")
                continue
            ac.require(len(transfers) == 1, f"{path}: expected one transfer from {prefix + caller}")
            site, dest, instruction = transfers[0]
            caller_transfers.append(dict(caller=prefix + caller, caller_entry=begin, site=site,
                                         target=dest, instruction_bytes=instruction.hex(),
                                         return_address=site + len(instruction)))
        bias = 0
        if isa == "riscv64":
            bias = 0x80000000
            ac.require(entry % 4 == 0 and 0x80000000 <= leaf + bias <= entry + bias
                       and entry + len(code) + lookahead + bias <= 0x100000000,
                       f"{path}: uniformly translated Bellatrix span exceeds Sail RAM")
        elif isa == "arm64":
            ac.require(0x4000 <= entry and entry % 4 == 0 and entry + len(code) <= 2**64, f"{path}: invalid ARM64 placement")
        else:
            ac.require(0x4000 <= entry and entry + len(code) <= 2**47, f"{path}: noncanonical x86 code range")
        bindings.append(dict(symbol=prefix + NAME, entry=entry, model_entry=entry + bias,
                             leaf=leaf, model_leaf=leaf + bias, translation=bias,
                             file_offset=file_offset(entry, len(code)), bytes=code.hex(),
                             leaf_offset=file_offset(leaf, len(leaf_code)), leaf_bytes=leaf_code.hex(),
                             leaf_sha256=hashlib.sha256(leaf_code).hexdigest(),
                             lookahead=lookahead, executable_span=body.hex(),
                             calls=calls, branches=branches, leaf_branches=leaf_branches,
                             caller_transfers=caller_transfers))
    return dict(binary=str(path), sha256=hashlib.sha256(data).hexdigest(),
                target=target, preset=preset, executable_mappings=mappings, bindings=bindings)


def lean_bytes(body):
    return "[" + ", ".join(f"0x{b:02x}" for b in bytes.fromhex(body)) + "]"


def write_placement_proof(path, isa, reports):
    namespace = f"Lantern.Proofs.{LEAN_ISA[isa]}.{SYMBOL}"
    module = "Witness"
    lines = [
        f"import LanternProofs.{LEAN_ISA[isa]}.{SYMBOL}.{module}",
        "",
        f"open {namespace}",
        "set_option maxRecDepth 12000",
        "",
    ]
    images = set()
    placements = set()
    witnesses = set()
    for report in reports:
        preset = report["preset"]
        for binding in report["bindings"]:
            body = binding["bytes"]
            leaf = binding["model_leaf"]
            pc = binding["model_entry"]
            img = (preset, body)
            if img not in images:
                lines.extend((f"example : (linkedBytes .{preset}).data.toList =",
                              f"  {lean_bytes(body)} := by decide", ""))
                images.add(img)
            pair = (pc, leaf)
            if pair not in placements:
                lines.extend((f"example : leafBase 0x{pc:x}#64 = 0x{leaf:x}#64 := by decide", ""))
                placements.add(pair)
            if isa == "x86_64":
                witness = (preset, pc)
                if witness not in witnesses:
                    lines.extend((
                        f"example := placementWitness .{preset} 0x{pc:x}#64 (by decide) (by decide)", "",
                    ))
                    witnesses.add(witness)
            if isa == "arm64":
                span = bytes.fromhex(binding["executable_span"])
                gap_bytes = span[len(bytes.fromhex(binding["leaf_bytes"])):pc - leaf]
                ac.require(len(gap_bytes) == 12, "ARM64 witness requires three intervening words")
                gap = tuple(int.from_bytes(gap_bytes[i:i+4], "little") for i in range(0, 12, 4))
                witness = (preset, leaf, gap)
                if witness not in witnesses:
                    words = ", ".join(f"0x{word:08x}#32" for word in gap)
                    lines.extend((
                        f"example := placementWitness .{preset} 0x{leaf:x}#64",
                        f"  (fun i => (#[{words}])[i.val]!) (by decide) (by decide)", "",
                    ))
                    witnesses.add(witness)
            if isa == "riscv64":
                span = bytes.fromhex(binding["executable_span"])
                gap = span[len(bytes.fromhex(binding["leaf_bytes"])):pc - leaf]
                tail = span[pc - leaf + len(bytes.fromhex(body)):]
                ac.require(len(gap) == 12 and len(tail) in (0, 2), "invalid RV64 gap or fetch lookahead")
                # The aligned 192-byte body retires without reading a tail.
                tail = tail.ljust(2, b"\0")
                witness = (preset, pc, gap, tail)
                if witness not in witnesses:
                    gap_values = ", ".join(f"0x{value:02x}#8" for value in gap)
                    tail_values = ", ".join(f"0x{value:02x}#8" for value in tail)
                    lines.extend((
                        f"example := placementWitness .{preset} 0x{pc:x}#64",
                        f"  (fun i => (#[{gap_values}])[i.val]!)",
                        f"  (fun i => (#[{tail_values}])[i.val]!) (by decide) (by decide) (by decide)", "",
                    ))
                    witnesses.add(witness)
    path.write_text("\n".join(lines), encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--directory", type=Path)
    parser.add_argument("--bodies", type=Path)
    parser.add_argument("--placement-proof", type=Path)
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--objdump", default="llvm-objdump")
    args = parser.parse_args()
    directory = args.directory or ac.ROOT / "build" / args.target
    reports = []
    bodies = {}
    for binary, preset, _ in profiles(directory, args.target):
        application = binary.name in {f"lantern-{preset}", f"lantern-{preset}.exe"}
        required = application or binary.name.startswith(f"runner-{preset}-bellatrix")
        record = bind_product(binary, args.target, preset, args.nm, args.objdump, required)
        if record:
            print(json.dumps(record))
            reports.append(record)
            for binding in record["bindings"]:
                body = binding["executable_span"]
                key = (preset, hashlib.sha256(bytes.fromhex(body)).hexdigest())
                bodies[key] = body
    if args.placement_proof:
        write_placement_proof(args.placement_proof, args.target.split("-", 1)[1], reports)
    if args.bodies:
        args.bodies.mkdir(parents=True, exist_ok=True)
        for (preset, digest), body in bodies.items():
            path = args.bodies / f"merge-complete-{args.target}-{preset}-{digest}.bin"
            path.write_bytes(bytes.fromhex(body))


if __name__ == "__main__":
    main()
