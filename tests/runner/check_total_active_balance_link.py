#!/usr/bin/env python3
"""Check the linked total-active-balance caller and both local callees."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_active_validator_indices_link import FORKS, executable_mappings, expected_variant

CHAIN = ("lantern_get_total_active_balance", "lantern_get_current_epoch", "lantern_compute_epoch_at_slot")
PRESETS = ("mainnet", "minimal")
TARGETS = ("linux-x86_64", "linux-arm64", "linux-riscv64", "macos-x86_64", "macos-arm64",
           "windows-x86_64", "windows-arm64")


def symbol_table(path):
    symbols = {}
    pattern = re.compile(
        rf"([0-9a-fA-F]+)\s+[Tt]\s+_?((?:lx_)?lantern_(?:{'|'.join(FORKS)})"
        r"_(?:get_total_active_balance|get_current_epoch|compute_epoch_at_slot))"
    )
    for line in subprocess.check_output(["llvm-nm", "--defined-only", path], text=True).splitlines():
        match = pattern.fullmatch(line.strip())
        if match:
            address, name = match.groups()
            ac.require(name not in symbols, f"{path}: duplicate symbol {name}")
            symbols[name] = int(address, 16)
    return symbols


def encode_immediate(value, bits, alignment):
    ac.require(value % alignment == 0, f"unaligned branch displacement {value}")
    value //= alignment
    limit = 1 << (bits - 1)
    ac.require(-limit <= value < limit, f"branch displacement out of range: {value * alignment}")
    return value % (limit * 2)


def gather_bits(immediate, targets):
    return sum(((immediate >> source) & 1) << bit for source, bit in targets)


def patched_riscv(image, offset, kind, delta):
    if kind == "R_RISCV_CALL_PLT":
        auipc, jalr = struct.unpack_from("<II", image, offset)
        # The current-epoch callee uses a normal call and returns separately.
        ac.require(auipc & 0xfff == 0x97 and jalr & 0xfffff == 0x80e7,
                   "expected unrelaxed AUIPC ra/JALR ra, ra")
        lo = (delta + 0x800) % 0x1000 - 0x800
        hi = encode_immediate((delta - lo) // 4096, 20, 1)
        struct.pack_into("<II", image, offset, (hi << 12) | 0x97, ((lo & 0xfff) << 20) | 0x80e7)
    elif kind == "R_RISCV_BRANCH":
        instruction, = struct.unpack_from("<I", image, offset)
        ac.require(instruction & 0x7f == 0x63, "expected RISC-V B-type branch")
        immediate = encode_immediate(delta, 12, 2)
        positions = [(11, 31), (10, 7)] + [(i, i + 8) for i in range(4)] + [
            (i, i + 21) for i in range(4, 10)]
        mask = sum(1 << bit for _, bit in positions)
        struct.pack_into("<I", image, offset, (instruction & ~mask) | gather_bits(immediate, positions))
    elif kind in ("R_RISCV_RVC_JUMP", "R_RISCV_RVC_BRANCH"):
        instruction, = struct.unpack_from("<H", image, offset)
        if kind == "R_RISCV_RVC_JUMP":
            ac.require(instruction & 0xe003 == 0xa001, "expected C.J")
            immediate = encode_immediate(delta, 11, 2)
            positions = list(enumerate((3, 4, 5, 11, 2, 7, 6, 9, 10, 8, 12)))
        else:
            ac.require(instruction & 0xc003 == 0xc001, "expected C.BEQZ or C.BNEZ")
            immediate = encode_immediate(delta, 8, 2)
            positions = list(enumerate((3, 4, 10, 11, 2, 5, 6, 12)))
        mask = sum(1 << bit for _, bit in positions)
        struct.pack_into("<H", image, offset, (instruction & ~mask) | gather_bits(immediate, positions))
    else:
        raise ac.ArtifactError(f"Unexpected RISC-V relocation {kind}")


def relocated(isa, raw, relocations, base, destination, callee):
    image = bytearray(raw)
    transfers = []
    for offset, symbol, kind in relocations:
        if symbol.startswith(".local+"):
            local_offset = int(symbol.removeprefix(".local+"), 0)
            ac.require(0 <= local_offset < len(image), f"local branch escapes {local_offset:#x}")
            ac.require(isa == "riscv64", "unexpected local relocation")
            patched_riscv(image, offset, kind, local_offset - offset)
            continue
        ac.require(symbol == callee, f"unexpected external target {symbol}")
        site = base + offset
        if isa == "x86_64":
            opcode = 0xe8 if callee == CHAIN[1] else 0xe9
            ac.require(kind == "rel32" and image[offset - 1] == opcode,
                       f"expected x86-64 rel32 transfer to {callee}")
            delta = destination - (site + 4)
            struct.pack_into("<I", image, offset, encode_immediate(delta, 32, 1))
        elif isa == "arm64":
            instruction, = struct.unpack_from("<I", image, offset)
            ac.require(kind == "call" and instruction >> 26 == 37, "expected ARM64 BL")
            delta = destination - site
            struct.pack_into("<I", image, offset, (37 << 26) | encode_immediate(delta, 26, 4))
        else:
            ac.require(kind == "R_RISCV_CALL_PLT", f"unexpected external RISC-V relocation {kind}")
            delta = destination - site
            patched_riscv(image, offset, kind, delta)
        transfers.append({"site": site, "target": destination, "displacement": delta})
    ac.require(len(transfers) == (1 if callee else 0), "unexpected number of external transfers")
    return bytes(image), transfers


def validate(path, target, preset, kind, profiles):
    os_name, isa = target.split("-")
    data = path.read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    mappings = list(executable_mappings(data, os_name, isa))
    symbols = symbol_table(path)

    def read(address, size):
        offsets = [offset + address - base for base, length, offset in mappings
                   if base <= address and address + size <= base + length]
        ac.require(len(offsets) == 1, f"{path}: {address:#x} + {size} lacks a unique executable mapping")
        return ac.chunk(data, offsets[0], size)

    for profile in profiles:
        for fork in FORKS:
            prefix = f"{'lx_' if profile == 'lx' else ''}lantern_{fork}_"
            names = [prefix + symbol.removeprefix("lantern_") for symbol in CHAIN]
            for symbol in names:
                ac.require(symbol in symbols, f"{path}: missing symbol {symbol}")
            bases = [symbols[name] for name in names]
            variants = [expected_variant(isa, symbol, os_name, preset, fork) for symbol in CHAIN]
            alignment = 1 if isa == "x86_64" else 4
            ac.require(all(base % alignment == 0 for base in bases), f"{path}: unaligned text")
            # The Sail model's aligned 4-byte fetch may read two bytes past a
            # final compressed instruction. Audit a readable mapped tail for
            # every image so the mapped artifact also covers the fetch span.
            padding = 2 if isa == "riscv64" else 0
            ranges = sorted((va, va + len(image) + padding)
                            for va, (image, _) in zip(bases, variants, strict=True))
            ac.require(all(va_end <= next_va for (_, va_end), (next_va, _) in zip(ranges, ranges[1:])),
                       f"{path}: overlapping caller or callee text")
            if isa == "x86_64":
                ac.require(ranges[-1][1] < 2**47, f"{path}: image is outside the lower canonical range")
            spans = []
            displacements = []
            for i, (base, (image, relocs)) in enumerate(zip(bases, variants, strict=True)):
                has_callee = i + 1 < len(CHAIN)
                expected, delta = relocated(isa, image, relocs, base,
                                            bases[i + 1] if has_callee else None,
                                            CHAIN[i + 1] if has_callee else None)
                loaded = read(base, len(image) + padding)
                ac.require(loaded[:len(image)] == expected, f"{path}: {names[i]} differs from relocated image")
                spans.append({"symbol": names[i], "address": base, "code_bytes": len(image),
                              "fetch_bytes": len(loaded), "sha256": hashlib.sha256(loaded).hexdigest()})
                displacements.extend(delta)
            sail = None
            if isa == "riscv64":
                start, end = ranges[0][0], ranges[-1][1]
                slide = 0 if start >= 0x80000000 else 0x80000000 - (start & ~0xfff)
                ac.require(0x80000000 <= start + slide and end + slide <= 0x100000000,
                           f"{path}: text does not fit the Sail RAM window")
                sail = {"text_slide": slide, "linked_text_in_ram": slide == 0}
            yield {"target": target, "preset": preset, "fork": fork, "kind": kind, "profile": profile,
                   "binary": str(path), "binary_sha256": digest, "code": spans,
                   "transfers": displacements, "sail": sail}


def address(value):
    return f"0x{value:x}#64"


def certify(directory, records):
    """Replay the concrete address arithmetic in the pinned ISA environments."""
    directory.mkdir(parents=True, exist_ok=True)
    modules = {
        "x86_64": "LanternModels.X86_64",
        "arm64": "LanternModels.ARM64",
        "riscv64": "LanternProofs.RISCV64.SailDataHelpers",
    }
    for isa, module in modules.items():
        claims = {}
        for record in records:
            if not record["target"].endswith("-" + isa):
                continue
            spans = record["code"]
            slide = record["sail"]["text_slide"] if isa == "riscv64" else 0
            for transfer in record["transfers"]:
                site = transfer["site"] + slide
                target = transfer["target"] + slide
                delta = transfer["displacement"]
                if isa == "x86_64":
                    rel = f"0x{delta % 2**32:x}#32"
                    term = f"{address(site + 4)} + ({rel}).signExtend 64 = {address(target)}"
                elif isa == "arm64":
                    term = f"Lantern.Models.ARM64.CallReach {address(site)} {address(target)}"
                else:
                    lo = (delta + 0x800) % 0x1000 - 0x800
                    hi = ((delta - lo) // 4096) % 2**20
                    term = (f"{address(site)} + ((0x{hi:x}#20).signExtend 64 <<< 12) + "
                            f"(0x{lo % 2**12:x}#12).signExtend 64 = {address(target)}")
                proof = "unfold Lantern.Models.ARM64.CallReach; decide" if isa == "arm64" else "decide"
                claims[f"example : {term} := by {proof}"] = None
            ordered = sorted(spans, key=lambda span: span["address"])
            for left, right in zip(ordered, ordered[1:]):
                base = left["address"] + slide
                limit = right["address"] + slide
                claims[f"example : ({address(base)}).toNat + {left['fetch_bytes']} ≤ "
                       f"({address(limit)}).toNat := by decide"] = None
            if isa == "riscv64":
                for span in spans:
                    base = span["address"] + slide
                    size = span["fetch_bytes"]
                    claims[f"example : Lantern.Proofs.RISCV64.SailData.RAMWindow {address(base)} {size} "
                           ":= by unfold Lantern.Proofs.RISCV64.SailData.RAMWindow; decide"] = None
        if not claims:
            continue
        certificate = directory / f"LinkedTotalActive{isa.upper()}.lean"
        certificate.write_text(f"import {module}\n\n" + "\n".join(claims) + "\n", encoding="utf-8")
        subprocess.run(["lake", "env", "lean", str(certificate)], stdout=sys.stderr, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("vectors", type=Path)
    parser.add_argument("targets", nargs="+", choices=TARGETS)
    parser.add_argument("--build", type=Path, help="also check the production builds in this directory")
    parser.add_argument("--lean-certificates", type=Path, help="kernel-check signed transfer and extent arithmetic")
    args = parser.parse_args()
    records = []
    for target in args.targets:
        ext = ".exe" if target.startswith("windows-") else ""
        for preset in PRESETS:
            records.extend(validate(args.vectors / target / (preset + ext), target, preset, "vector", ("scalar",)))
            if args.build:
                profiles = ("scalar",) if target.endswith("-riscv64") else ("scalar", "lx")
                records.extend(validate(args.build / target / ("lantern-" + preset + ext),
                                        target, preset, "production", profiles))
    if args.lean_certificates:
        certify(args.lean_certificates, records)
    print(json.dumps({"passed": True, "linked_variants": len(records), "records": records}, indent=2))


if __name__ == "__main__":
    main()
