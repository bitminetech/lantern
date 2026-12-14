#!/usr/bin/env python3
"""Bind the Gloas bid eligibility chain in loaded ELF, PE and Mach-O text."""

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
from check_active_validator_indices_link import bitvecs, executable_mappings, uint8s, words
from check_deposit_tree_root_linked import relocation_disp, signed
from check_get_seed_linked import profiles
from check_sha256_short_linked import symbol_addresses

CALLER = "lantern_can_builder_cover_bid"
CALLEE = "lantern_get_pending_balance_to_withdraw_for_builder"
DIRECT_CALL_KIND = {"x86_64": "rel32", "arm64": "call", "riscv64": "R_RISCV_CALL_PLT"}


@cache
def model_image(isa, os_name, preset, function):
    path = ac.lean_image_path(ac.ROOT, isa, function)
    name, _, images, relocations, variants = ac.parse_lean_image(path, isa)
    indices = [index for os_variant, preset_variant, fork, index in variants
               if os_variant in (None, os_name) and preset_variant == preset and fork == "gloas"]
    ac.require(name == function and len(indices) == 1, f"{path}: expected one {os_name}/{preset}/gloas image")
    return images[indices[0]], relocations[indices[0]]


def decode_relocation(isa, kind, code, offset):
    if kind in ("R_RISCV_RVC_BRANCH", "R_RISCV_RVC_JUMP"):
        half, = struct.unpack_from("<H", code, offset)
        if kind == "R_RISCV_RVC_BRANCH":
            ac.require((half & 0xe003) in (0xc001, 0xe001), f"expected C.BEQZ/C.BNEZ at +{offset:#x}")
            imm = ((half >> 12 & 1) << 8 | (half >> 10 & 3) << 3 |
                   (half >> 5 & 3) << 6 | (half >> 3 & 3) << 1 | (half >> 2 & 1) << 5)
            return signed(imm, 9), half & 0xe383, 2
        ac.require(half & 0xe003 == 0xa001, f"expected C.J at +{offset:#x}")
        imm = ((half >> 12 & 1) << 11 | (half >> 11 & 1) << 4 |
               (half >> 9 & 3) << 8 | (half >> 8 & 1) << 10 | (half >> 7 & 1) << 6 |
               (half >> 6 & 1) << 7 | (half >> 3 & 7) << 1 | (half >> 2 & 1) << 5)
        return signed(imm, 12), half & 0xe003, 2
    return relocation_disp(isa, kind, code, offset)


def bind_body(isa, os_name, preset, read, address, function, callee):
    model, relocations = model_image(isa, os_name, preset, function)
    actual = read(address, len(model))
    fixed_actual = bytearray(actual)
    fixed_model = bytearray(model)
    direct = []
    for offset, target, kind in relocations:
        displacement, fixed, width = decode_relocation(isa, kind, actual, offset)
        _, model_fixed, model_width = decode_relocation(isa, kind, model, offset)
        ac.require(width == model_width and fixed == model_fixed,
                   f"{function}+{offset:#x}: immutable relocated instruction bits differ")
        destination = address + offset + displacement
        if target.startswith(".local+"):
            local = int(target.removeprefix(".local+"), 16)
            ac.require(local < len(model), f"{function}+{offset:#x}: local branch leaves modeled body")
            expected = address + local
        else:
            ac.require(function == CALLER and target == CALLEE and kind == DIRECT_CALL_KIND[isa],
                       f"{function}+{offset:#x}: unexpected callee {target}")
            expected = callee
            if isa == "riscv64":
                ac.require(destination & 1 == 0, f"{function}+{offset:#x}: unaligned direct call sum")
            site_offset = offset - 1 if isa == "x86_64" else offset
            direct.append(dict(site=address + site_offset, relocation_offset=offset,
                               target=destination, displacement=destination - (address + offset + (4 if isa == "x86_64" else 0)),
                               instruction_bytes=actual[site_offset:offset + width].hex()))
        ac.require(destination == expected,
                   f"{function}+{offset:#x}: reached {destination:#x}, expected {expected:#x}")
        fixed_actual[offset:offset + width] = fixed.to_bytes(width, "little")
        fixed_model[offset:offset + width] = model_fixed.to_bytes(width, "little")
    ac.require(len(direct) == (1 if function == CALLER else 0), f"{function}: wrong direct call count")
    ac.require(fixed_actual == fixed_model, f"{function}: linked executable body differs from {isa} proof image")
    return actual, direct


def bind_product(path, target, preset, include_lx, nm):
    os_name, isa = target.split("-", 1)
    data = path.read_bytes()
    symbols = symbol_addresses(path, nm)
    mappings = list(executable_mappings(data, os_name, isa))

    def read(address, size):
        file_offsets = [offset + address - start for start, length, offset in mappings
                        if start <= address and address + size <= start + length]
        ac.require(len(file_offsets) == 1, f"{path}: ambiguous or missing executable range {address:#x}+{size:#x}")
        return ac.chunk(data, file_offsets[0], size)

    def address(prefix, function):
        name = prefix + "lantern_gloas_" + function.removeprefix("lantern_")
        targets = symbols.get(name, set())
        ac.require(len(targets) == 1, f"{path}: expected one Gloas definition for {name}")
        return next(iter(targets))

    records = []
    for prefix in ("", "lx_") if include_lx else ("",):
        caller_base = address(prefix, CALLER)
        callee_base = address(prefix, CALLEE)
        caller, [call] = bind_body(isa, os_name, preset, read, caller_base, CALLER, callee_base)
        callee, _ = bind_body(isa, os_name, preset, read, callee_base, CALLEE, 0)
        if isa == "riscv64":
            ac.require(caller_base % 4 == 0 and callee_base % 4 == 0, "unaligned Sail entry")
            tail = 2  # A final compressed instruction can fetch another halfword.
        else:
            tail = 0
        caller_fetch = read(caller_base, len(caller) + tail)
        callee_fetch = read(callee_base, len(callee) + tail)
        ac.require(callee_base + len(callee_fetch) <= caller_base or
                   caller_base + len(caller_fetch) <= callee_base, "overlapping code images")
        record = dict(caller=caller_base, callee=callee_base, call=call,
                      namespace=prefix, caller_extent=len(caller), callee_extent=len(callee),
                      caller_fetch_bytes=caller_fetch.hex(), callee_fetch_bytes=callee_fetch.hex())
        if isa == "riscv64":
            low = min(caller_base, callee_base)
            high = max(caller_base + len(caller_fetch), callee_base + len(callee_fetch))
            bias = 0 if 0x80000000 <= low < high <= 0x100000000 else 0x80000000
            ac.require(0x80000000 <= low + bias < high + bias <= 0x100000000,
                       "linked RV64 chain cannot fit in Sail RAM")
            record.update(sail_bias=bias, sail_caller=caller_base + bias, sail_callee=callee_base + bias)
        records.append(record)
    return dict(binary=str(path), sha256=hashlib.sha256(data).hexdigest(), target=target, preset=preset,
                executable_mappings=mappings, bindings=records)


def write_certificate(path, target, products):
    isa = target.split("-", 1)[1]
    namespace = f"Lantern.Proofs.{isa.upper()}.{CALLER}"
    callee_namespace = f"Lantern.Proofs.{isa.upper()}.{CALLEE}"
    proof = "Linked" if isa == "riscv64" else "Equal"
    claims = []
    for product in products:
        p = f"Lantern.Models.Preset.{product['preset']}"
        for rec in product["bindings"]:
            call = rec["call"]
            caller = bytes.fromhex(rec["caller_fetch_bytes"])[:rec["caller_extent"]]
            callee = bytes.fromhex(rec["callee_fetch_bytes"])[:rec["callee_extent"]]
            base, dest = rec["caller"], rec["callee"]
            if isa == "x86_64":
                delta = f"0x{call['displacement'] % 2**64:x}#64"
                claims.extend((
                    f"(0x{base:x}#64 + 0x51#64 + {delta}) = 0x{dest:x}#64",
                    f"(({delta}).setWidth 32).signExtend 64 = {delta}",
                    f"(linkedBytes {p} {delta}).data.toList = {uint8s(caller)}",
                    f"({callee_namespace}.presetBytes {p}).data.toList = {uint8s(callee)}",
                ))
            elif isa == "arm64":
                claims.extend((
                    f"linkedWords {p} 0x{base:x}#64 0x{dest:x}#64 = {bitvecs(words(caller), 32)}",
                    f"(CalleeTrace.presetWords {p}).toList = {bitvecs(words(callee), 32)}",
                    f"CallReach 0x{call['site']:x}#64 0x{dest:x}#64",
                ))
            else:
                hi, lo = struct.unpack("<II", bytes.fromhex(call["instruction_bytes"]))
                placement = (f"(⟨0x{rec['sail_caller']:x}#64, 0x{rec['sail_callee']:x}#64, "
                             f"0x{hi >> 12:x}#20, 0x{lo >> 20:x}#12⟩ : Placement)")
                claims.extend((
                    f"{placement}.Valid {p}",
                    f"(List.range {len(caller)}).map (linkedByte {p} 0x{hi >> 12:x}#20 "
                    f"0x{lo >> 20:x}#12) = {bitvecs(caller, 8)}",
                    f"(List.range {len(callee)}).map (CalleeTrace.linkedByte {p}) = {bitvecs(callee, 8)}",
                ))
    lines = [f"import LanternProofs.{isa.upper()}.{CALLER}.{proof}",
             "set_option maxRecDepth 20000", f"open {namespace}", ""]
    for i, claim in enumerate(dict.fromkeys(claims)):
        # Only reducible arithmetic and exact byte-array comparisons enter these claims.
        tactic = "decide +kernel"
        if isa == "arm64" and claim.startswith("CallReach"):
            tactic = "unfold CallReach; decide +kernel"
        if isa == "riscv64" and ".Valid " in claim:
            tactic = "unfold Placement.Valid Placement.CallReach Lantern.Proofs.RISCV64.SailData.RAMWindow; decide +kernel"
        lines.append(f"theorem binding_{i} : {claim} := by {tactic}")
        lines.append(f"#print axioms binding_{i}")
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--target", required=True, choices=sorted(
        f"{os_name}-{isa}" for isa, oses in ac.OSES.items() for os_name in oses))
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--certificate", type=Path, help="emit a Lean certificate for every checked placement")
    args = parser.parse_args()
    try:
        products = []
        for binary, preset, _ in profiles(args.directory, args.target):
            include_lx = binary.name.startswith("lantern-") and args.target != "linux-riscv64"
            product = bind_product(binary, args.target, preset, include_lx, args.nm)
            print(json.dumps(product))
            if args.certificate:
                products.append(product)
        if args.certificate:
            write_certificate(args.certificate, args.target, products)
    except (ac.ArtifactError, OSError, KeyError, struct.error, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
