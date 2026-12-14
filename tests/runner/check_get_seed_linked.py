#!/usr/bin/env python3
"""Check the seed, RANDAO, short SHA and pinned SHA bytes at their linked addresses."""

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
from check_sha256_short_linked import executable_text, model_callee, patched_body, symbol_addresses

SEED = "lantern_get_seed"
MIX = "lantern_get_randao_mix"
SHORT = "lantern_sha256_short"


@cache
def function_image(target, preset, fork, function):
    os_name, isa = target.split("-", 1)
    _, _, images, relocations, variants = ac.parse_lean_image(
        ac.lean_image_path(ac.ROOT, isa, function), isa
    )
    indices = {
        index for os_variant, preset_variant, fork_variant, index in variants
        if os_variant in (None, os_name) and preset_variant == preset
        and fork_variant in (None, fork)
    }
    ac.require(len(indices) == 1, f"{target}/{preset}/{fork}: ambiguous {function} image")
    index = next(iter(indices))
    return images[index], relocations[index]


def sign_extend(value, bits):
    sign = 1 << (bits - 1)
    return (value ^ sign) - sign


def signed_call(isa, read, entry, offset):
    """Decode a direct call as executed, including signed immediates and RV64's low-bit clear."""
    site = entry + offset
    if isa == "x86_64":
        site -= 1  # Normalized x86 relocations point at the rel32 field.
        code = read(site, 5)
        ac.require(code[0] == 0xE8, f"{site:#x}: expected CALL rel32")
        displacement, = struct.unpack_from("<i", code, 1)
        return site + 5 + displacement, displacement, code[1:]
    if isa == "arm64":
        code = read(site, 4)
        word, = struct.unpack("<I", code)
        ac.require(word >> 26 == 0x25, f"{site:#x}: expected BL imm26")
        displacement = 4 * sign_extend(word & 0x3FFFFFF, 26)
        return site + displacement, displacement, code
    code = read(site, 8)
    upper, lower = struct.unpack("<II", code)
    ac.require(upper & 0xFFF == 0x097 and lower & 0xFFFFF == 0x080E7,
               f"{site:#x}: expected AUIPC ra; JALR ra, ra")
    displacement = (sign_extend(upper >> 12, 20) << 12) + sign_extend(lower >> 20, 12)
    return (site + displacement) & ~1, displacement, code


def patched_branch(expected, offset, target):
    """Encode the Linux RV64 local BLTU relocation, retaining all register and opcode bits."""
    displacement = target - offset
    ac.require(displacement % 2 == 0 and -4096 <= displacement < 4096,
               f"branch {offset:#x} cannot reach {target:#x}")
    branch, = struct.unpack_from("<I", expected, offset)
    ac.require(branch & 0x707F == 0x6063, f"{offset:#x}: expected BLTU")
    immediate = (((displacement >> 12) & 1) << 31 |
                 ((displacement >> 5) & 0x3F) << 25 |
                 ((displacement >> 1) & 0xF) << 8 |
                 ((displacement >> 11) & 1) << 7)
    struct.pack_into("<I", expected, offset, branch | immediate)


def native_placement(isa, mix, short, seed, crypto, crypto_extent):
    """Check the scalar model's executable span assumptions at the native link addresses."""
    end = crypto + crypto_extent
    ac.require(0 <= mix < end <= 2**64, "seed execution span wraps the address space")
    if isa == "x86_64":
        ac.require(end <= 2**47 or mix >= 2**64 - 2**47, "seed execution span is not canonical")
    else:
        ac.require(all(address % 4 == 0 for address in (mix, short, seed, crypto)),
                   "linked ARM64 function entries are not instruction aligned")
    return dict(base=mix, extent=end - mix, seed_offset=seed - mix, short_offset=short - mix,
                crypto_offset=crypto - mix)


def sail_placement(mix, short, seed, crypto, crypto_extent):
    """Relocate the linked RV64 interval uniformly into the scalar Sail RAM window."""
    bias = 0x80000000
    first = mix + bias
    last = crypto + crypto_extent + bias
    ac.require(0x80000000 <= first < last <= 0x100000000,
               "seed execution span cannot be uniformly relocated into Sail RAM")
    ac.require(mix % 4 == 0 and short % 8 == 0 and seed % 2 == 0 and (crypto - short) % 8 == 0,
               "linked RV64 seed call targets lack the scalar fetch alignment")
    return dict(base=first, extent=last - first, seed_offset=seed - mix, short_offset=short - mix,
                crypto_offset=crypto - mix, relocation_bias=bias)


def check(path, target, preset, build, nm, accelerated):
    os_name, isa = target.split("-", 1)
    text_base, text = executable_text(path, os_name, isa)
    symbols = symbol_addresses(path, nm)

    def read(address, size):
        return ac.chunk(text, address - text_base, size)

    def address(name):
        addresses = symbols.get(name, set())
        ac.require(len(addresses) == 1, f"{path}: expected unique symbol {name}")
        return next(iter(addresses))

    bindings = []
    namespaces = ("", "lx_") if target != "linux-riscv64" and path.name.startswith("lantern-") else ("",)
    for prefix in namespaces:
        is_accelerated = accelerated or bool(prefix)
        crypto = address(prefix + "crypto_sha256")
        crypto_bytes = model_callee(ac.ROOT, build, target, os_name, isa, is_accelerated)
        ac.require(read(crypto, len(crypto_bytes)) == crypto_bytes, f"{path}: linked SHA callee differs")
        for fork in ac.FORKS:
            seed = address(prefix + f"lantern_{fork}_get_seed")
            mix = address(prefix + f"lantern_{fork}_get_randao_mix")
            seed_bytes, seed_relocs = function_image(target, preset, fork, SEED)
            mix_bytes, mix_relocs = function_image(target, preset, fork, MIX)
            short_bytes, short_relocs = function_image(target, preset, fork, SHORT)
            ac.require(not mix_relocs and read(mix, len(mix_bytes)) == mix_bytes,
                       f"{path}: {fork} linked RANDAO callee differs")
            expected = bytearray(seed_bytes)
            direct = {}
            for offset, callee, kind in seed_relocs:
                if callee.startswith(".local+"):
                    ac.require(isa == "riscv64" and kind == "R_RISCV_BRANCH",
                               f"{path}: unexpected local seed relocation {kind}")
                    patched_branch(expected, offset, int(callee.split("+", 1)[1], 16))
                    continue
                ac.require(callee in (MIX, SHORT) and callee not in direct,
                           f"{path}: unexpected seed callee {callee}")
                destination, displacement, operand = signed_call(isa, read, seed, offset)
                expected[offset:offset + len(operand)] = operand
                direct[callee] = dict(site_offset=offset, target=destination,
                                      displacement=displacement, operand=operand.hex())
            ac.require(set(direct) == {MIX, SHORT} and direct[MIX]["target"] == mix,
                       f"{path}: {fork} seed calls the wrong RANDAO address")
            short = direct[SHORT]["target"]
            ac.require(mix + len(mix_bytes) <= short and short + len(short_bytes) <= seed
                       and seed + len(seed_bytes) <= crypto,
                       f"{path}: {fork} linked function intervals overlap or are out of order")
            ac.require(read(seed, len(seed_bytes)) == expected, f"{path}: {fork} linked seed bytes differ")
            short_calls = [(offset, callee) for offset, callee, _ in short_relocs
                           if not callee.startswith(".local+")]
            ac.require(len(short_calls) == 1 and short_calls[0][1] == "crypto_sha256",
                       f"{path}: unexpected short SHA call graph")
            short_site = short_calls[0][0]
            destination, displacement, operand = signed_call(isa, read, short, short_site)
            ac.require(destination == crypto, f"{path}: {fork} short SHA calls the wrong crypto address")
            ac.require(read(short, len(short_bytes)) == patched_body(short_bytes, isa, short, crypto),
                       f"{path}: {fork} linked short SHA callee differs")
            binding = dict(
                fork=fork, profile="accelerated" if is_accelerated else "scalar",
                seed=seed, seed_extent=len(seed_bytes), mix=mix, mix_extent=len(mix_bytes),
                short=short, short_extent=len(short_bytes), crypto=crypto,
                crypto_extent=len(crypto_bytes), direct_calls=direct,
                crypto_call=dict(site_offset=short_site, target=destination,
                                 displacement=displacement, operand=operand.hex()),
            )
            if isa == "riscv64":
                binding["sail_placement"] = sail_placement(mix, short, seed, crypto, len(crypto_bytes))
            else:
                binding["native_placement"] = native_placement(isa, mix, short, seed, crypto, len(crypto_bytes))
            bindings.append(binding)
    return dict(binary=str(path), binary_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                target=target, preset=preset, text_base=text_base, text_extent=len(text),
                bindings=bindings)


def profiles(directory, target):
    suffix = ".exe" if target.startswith("windows-") else ""
    variants = ("", "-bls-off") if target == "linux-riscv64" else (
        "", "-bls-off", "-sha", "-bls-off-sha"
    )
    for preset in ac.PRESETS:
        yield directory / f"lantern-{preset}{suffix}", preset, False
        for fork in ac.FORKS:
            for variant in variants:
                yield directory / f"runner-{preset}-{fork}{variant}{suffix}", preset, variant.endswith("-sha")



def write_rv_placement_proofs(path, reports):
    """Emit kernel-checkable facts about the actual linked instructions rebased into Sail RAM."""
    layouts = set()
    lines = [
        "import LanternProofs.RISCV64.lantern_get_seed.Linked",
        "",
        "open Lantern.RISCV64.lantern_get_seed",
        "",
    ]
    for report in reports:
        for binding in report["bindings"]:
            placement = binding["sail_placement"]
            mix_call = binding["direct_calls"][MIX]["operand"]
            short_call = binding["direct_calls"][SHORT]["operand"]
            crypto_call = binding["crypto_call"]["operand"]
            signature = (*placement.values(), mix_call, short_call, crypto_call)
            if signature in layouts:
                continue
            layouts.add(signature)
            index = len(layouts)
            layout = f"layout{index}"
            theorem = f"linked{index}"
            base = placement["base"]
            short_offset = placement["short_offset"]
            seed_offset = placement["seed_offset"]
            extent = placement["extent"]
            bias = placement["relocation_bias"]
            mix_hi, mix_lo = struct.unpack("<II", bytes.fromhex(mix_call))
            sha_hi, sha_lo = struct.unpack("<II", bytes.fromhex(short_call))
            crypto_bytes = ", ".join(f"{byte:#04x}#8" for byte in bytes.fromhex(crypto_call))
            modeled_bytes = ", ".join(f"cryptoBody[{offset}]!" for offset in range(44, 52))
            lines += [
                f"-- {Path(report['binary']).name}, {binding['fork']}",
                f"private def {layout} : Layout := ⟨{base:#x}#64, {short_offset}, {seed_offset}, {extent}⟩",
                f"theorem {theorem} :",
                f"    let cryptoBody := Lantern.RISCV64.lantern_sha256_short.patchedCallerBytes {layout}.shortSpan",
                f"    Placement {layout} ∧",
                f"    {layout}.mix = {binding['mix'] + bias:#x}#64 ∧",
                f"    {layout}.short = {binding['short'] + bias:#x}#64 ∧",
                f"    {layout}.caller = {binding['seed'] + bias:#x}#64 ∧",
                f"    {layout}.crypto = {binding['crypto'] + bias:#x}#64 ∧",
                f"    callUpper {layout}.mixDisp = {mix_hi:#010x}#32 ∧",
                f"    callLower {layout}.mixDisp = {mix_lo:#010x}#32 ∧",
                f"    callUpper {layout}.shortDisp = {sha_hi:#010x}#32 ∧",
                f"    callLower {layout}.shortDisp = {sha_lo:#010x}#32 ∧",
                f"    [{modeled_bytes}] = [{crypto_bytes}] := by",
                "  exact ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide,",
                "    by decide, by decide, by decide, by decide, by decide⟩, by decide⟩",
                f"#print axioms {theorem}",
                "",
            ]
    path.write_text("\n".join(lines), encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="directory with linked native binaries and runners")
    parser.add_argument("--target", required=True, choices=sorted(
        f"{os_name}-{isa}" for isa, oses in ac.OSES.items() for os_name in oses))
    parser.add_argument("--build", type=Path, default=ac.ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--lean-rv-placement", type=Path,
                        help="emit a Lean file checking actual Linux RV64 call words and Sail placement")
    args = parser.parse_args()
    if args.lean_rv_placement and args.target != "linux-riscv64":
        parser.error("--lean-rv-placement requires linux-riscv64")
    try:
        reports = []
        for binary, preset, accelerated in profiles(args.directory, args.target):
            report = check(binary, args.target, preset, args.build, args.nm, accelerated)
            print(json.dumps(report))
            if args.lean_rv_placement:
                reports.append(report)
        if args.lean_rv_placement:
            write_rv_placement_proofs(args.lean_rv_placement, reports)
    except (ac.ArtifactError, OSError, KeyError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
