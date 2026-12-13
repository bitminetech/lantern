#!/usr/bin/env python3
"""Check the actual linked KZG-to-short-SHA-to-crypto call chain."""
import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
import check_sha256_short_linked as short

SUFFIX = "kzg_commitment_to_versioned_hash"
CALLER = f"lantern_{SUFFIX}"
FORKS = ("deneb", "electra", "fulu", "gloas")
CALL_SITES = {"x86_64": 25, "arm64": 28, "riscv64": 16}
OPERANDS = {"x86_64": (26, 4, "rel32"), "arm64": (28, 4, "call"),
            "riscv64": (16, 8, "R_RISCV_CALL_PLT")}
SHORT_SITES = {"x86_64": 54, "arm64": 68, "riscv64": 44}


def signed(value, bits):
    return (value ^ (1 << (bits - 1))) - (1 << (bits - 1))


def call_target(isa, read, site):
    if isa == "x86_64":
        opcode, displacement = struct.unpack("<Bi", read(site, 5))
        ac.require(opcode == 0xE8, f"{site:#x}: expected CALL rel32")
        return site + 5 + displacement
    if isa == "arm64":
        word, = struct.unpack("<I", read(site, 4))
        ac.require(word >> 26 == 0x25, f"{site:#x}: expected BL")
        return site + 4 * signed(word & 0x3FFFFFF, 26)
    hi, lo = struct.unpack("<II", read(site, 8))
    ac.require(hi & 0xFFF == 0x097 and lo & 0xFFFFF == 0x080E7,
               f"{site:#x}: expected AUIPC ra and JALR ra, ra")
    return (site + (signed(hi >> 12, 20) << 12) + signed(lo >> 20, 12)) & ~1


@cache
def images(isa, os_name, preset):
    result = {}
    for symbol in (CALLER, short.FN):
        _, _, bodies, relocs, variants = ac.parse_lean_image(
            ac.lean_image_path(ac.ROOT, isa, symbol), isa)
        selected = {i for os_, preset_, _, i in variants
                    if os_ in (None, os_name) and preset_ == preset}
        ac.require(len(selected) == 1, f"{isa}/{os_name}/{preset}: divergent {symbol} images")
        index = next(iter(selected))
        result[symbol] = (bodies[index], relocs[index])
    return result


def check_scalar_layout(isa, caller, sha, crypto, binary):
    if isa == "x86_64":
        image_size, caller_size = 1200, 44
        ac.require(sha < 1 << 47 and crypto + image_size <= 1 << 47,
                   f"{binary}: scalar x86-64 code must lie in low canonical addresses")
    elif isa == "arm64":
        image_size, caller_size = 896, 56
        ac.require(not (sha % 4 or caller % 4 or crypto % 4),
                   f"{binary}: scalar ARM64 code must be word aligned")
    else:
        image_size, caller_size = 0x540, 42
        ac.require(not (sha % 8 or caller % 8 or crypto % 8),
                   f"{binary}: scalar RISC-V code must be 8-byte aligned")
    ac.require(caller + caller_size <= crypto and crypto + image_size <= 1 << 64,
               f"{binary}: scalar linked image does not satisfy the modeled text bounds")
    return dict(model_entry_offset=caller - sha, model_text_span=crypto + image_size - sha)


@cache
def fork_wrapper_distance(build, target, preset, fork, prefix, nm):
    directory = build / target / preset
    if prefix:
        directory /= "lx"
    obj = directory / f"{fork}.o"
    symbols = short.symbol_addresses(obj, nm)
    callers = symbols.get(f"{prefix}lantern_{fork}_{SUFFIX}", ())
    wrappers = symbols.get(short.FN, ())
    ac.require(len(callers) == len(wrappers) == 1, f"{obj}: expected one caller and short SHA wrapper")
    return next(iter(callers)) - next(iter(wrappers))


def check(binary, build, target, preset, nm, accelerated):
    os_name, isa = target.split("-", 1)
    text_base, text = short.executable_text(binary, os_name, isa)
    symbols = short.symbol_addresses(binary, nm)

    def read(address, size):
        return ac.chunk(text, address - text_base, size)

    source = images(isa, os_name, preset)
    caller_bytes, relocs = source[CALLER]
    off, width, kind = OPERANDS[isa]
    ac.require(relocs == [(off, short.FN, kind)], f"{target}: unexpected KZG relocations")
    short_bytes, short_relocs = source[short.FN]
    ac.require([s for _, s, _ in short_relocs if not s.startswith(".local+")] == [short.SHA],
               f"{target}: unexpected short SHA relocations")
    names = {}
    profiles = {}
    linked = set(symbols.get(CALLER, ()))
    for prefix in ("", "lx_"):
        symbol = prefix + short.SHA
        callees = symbols.get(symbol, set())
        qualified = {fork: symbols.get(f"{prefix}lantern_{fork}_{SUFFIX}", ()) for fork in FORKS}
        if prefix and not callees:
            main_program = binary.name.removesuffix(".exe") == f"lantern-{preset}"
            ac.require(not any(qualified.values()) and (isa == "riscv64" or not main_program),
                       f"{binary}: missing LX crypto entry")
            continue
        ac.require(len(callees) == 1, f"{binary}: expected one {symbol}")
        address, = callees
        profile = accelerated or bool(prefix)
        model = short.model_callee(ac.ROOT, build, target, os_name, isa, profile)
        actual = read(address, len(model))
        ac.require(actual == model, f"{binary}: {symbol} differs from pinned bytes")
        ac.require(address not in profiles, f"{binary}: overlapping crypto entries")
        profiles[address] = (prefix, "accelerated" if profile else "scalar", hashlib.sha256(actual).hexdigest())
        for fork, entries in qualified.items():
            ac.require(len(entries) == 1, f"{binary}: expected one {prefix}{fork} KZG caller")
            entry, = entries
            ac.require(entry not in names, f"{binary}: duplicate qualified KZG entry {entry:#x}")
            names[entry] = (prefix, fork)
            linked.add(entry)

    ac.require(linked, f"{binary}: missing KZG entries")
    bindings = []
    for caller in sorted(linked):
        actual = read(caller, len(caller_bytes))
        ac.require(actual[:off] == caller_bytes[:off] and actual[off + width:] == caller_bytes[off + width:],
                   f"{binary}: KZG body at {caller:#x} differs from Lean image")
        site = caller + CALL_SITES[isa]
        sha = call_target(isa, read, site)
        labeled = symbols.get(short.FN, ())
        ac.require(not labeled or sha in labeled, f"{binary}: {sha:#x} is not a named short SHA wrapper")
        crypto = call_target(isa, read, sha + SHORT_SITES[isa])
        ac.require(crypto in profiles, f"{binary}: {crypto:#x} is not a known crypto SHA entry")
        prefix, profile, sha_hash = profiles[crypto]
        # Mach-O may omit local wrapper names. Use the fork object's local
        # symbol distance and also verify the fork's separately linked seed call.
        fork = None
        if caller in names:
            expected_prefix, fork = names[caller]
            ac.require(prefix == expected_prefix, f"{binary}: {fork} crosses implementation profiles")
            if isa != "riscv64":
                seed = symbols.get(f"{prefix}lantern_{fork}_get_seed", set())
                ac.require(len(seed) == 1 and short.seed_call_target(
                    isa, read, next(iter(seed)), short.seed_relocation_offset(build, target, preset, fork)) == sha,
                           f"{binary}: {fork} KZG and seed name different short SHA wrappers")
            if not labeled:
                ac.require(caller - sha == fork_wrapper_distance(build, target, preset, fork, prefix, nm),
                           f"{binary}: {fork} KZG call differs from the fork object's local binding")
        if labeled:
            preceding = [a for a in labeled if a < caller]
            ac.require(preceding and max(preceding) == sha,
                       f"{binary}: KZG at {caller:#x} targets the wrong fork's wrapper")
        ac.require(sha + len(short_bytes) <= caller and caller + len(actual) <= crypto,
                   f"{binary}: KZG, wrapper and SHA image order")
        ac.require(read(sha, len(short_bytes)) == short.patched_body(short_bytes, isa, sha, crypto),
                   f"{binary}: short SHA body at {sha:#x} differs from Lean image")
        layout = check_scalar_layout(isa, caller, sha, crypto, binary) if profile == "scalar" else {}
        instruction = read(site, 5 if isa == "x86_64" else width)
        bindings.append(dict(caller=hex(caller), fork=fork, call_site=hex(site),
                             call_bytes=instruction.hex(), short_sha=hex(sha),
                             crypto_sha=hex(crypto), profile=profile, crypto_sha256=sha_hash, **layout))
    return dict(binary=str(binary), target=target, preset=preset,
                binary_sha256=hashlib.sha256(binary.read_bytes()).hexdigest(),
                executable_text_vaddr=hex(text_base), executable_text_size=len(text), bindings=bindings)


def write_riscv_lean(output, results):
    """Check each actual RV64 backward displacement with the pinned Sail decoder."""
    sites = {}
    for result in results:
        for binding in result["bindings"]:
            displacement = int(binding["short_sha"], 16) - int(binding["call_site"], 16)
            words = struct.unpack("<2I", bytes.fromhex(binding["call_bytes"]))
            ac.require(sites.setdefault(displacement, words) == words, "inconsistent RV64 call words")

    header = """import LanternProofs.RISCV64.lantern_kzg_commitment_to_versioned_hash.Linked

open LeanRV64D LeanRV64D.Functions
open Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.lantern_kzg_commitment_to_versioned_hash
"""
    with output.open("w") as lean:
        lean.write(header)
        for i, (disp, (hi, lo)) in enumerate(sorted(sites.items())):
            lean.write(f"""
private def disp{i} := BitVec.ofInt 64 ({disp})

theorem words{i} :
    auipc disp{i} = 0x{hi:08x}#32 ∧ jalr disp{i} = 0x{lo:08x}#32 ∧
    computedDisp disp{i} = disp{i} := by decide

theorem decode{i} (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x{hi:08x}#32).run m =
        .ok (.Make_instruction_U (.UTYPE (upper disp{i}, .Regidx 1#5, .AUIPC))) m ∧
    (ext_decode 0x{lo:08x}#32).run m =
        .ok (.Make_instruction_J (.JALR (lower disp{i}, .Regidx 1#5, .Regidx 1#5))) m := by
  simpa only [words{i}.1, words{i}.2.1] using callWordsDecode disp{i} m board
#print axioms decode{i}
""")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path, required=True)
    parser.add_argument("--target", required=True,
                        choices=sorted(f"{os}-{isa}" for isa, oses in ac.OSES.items() for os in oses))
    parser.add_argument("--build", type=Path, default=ac.ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--riscv-lean", type=Path, metavar="OUTPUT",
                        help="Write Lean checks for actual relocated RISC-V call words")
    args = parser.parse_args()
    if args.riscv_lean and args.target != "linux-riscv64":
        parser.error("--riscv-lean requires --target linux-riscv64")
    results = []
    try:
        suffix = ".exe" if args.target.startswith("windows-") else ""
        profiles = ("", "-bls-off")
        if not args.target.endswith("riscv64"):
            profiles += ("-sha", "-bls-off-sha")
        for preset in ac.PRESETS:
            native = args.directory / f"lantern-{preset}{suffix}"
            results.append(check(native, args.build, args.target, preset, args.nm, False))
            for fork in ac.FORKS:
                for profile in profiles:
                    runner = args.directory / f"runner-{preset}-{fork}{profile}{suffix}"
                    results.append(check(runner, args.build, args.target, preset, args.nm,
                                         profile.endswith("-sha")))
        for result in results:
            print(json.dumps(result))
        if args.riscv_lean:
            write_riscv_lean(args.riscv_lean, results)
    except (OSError, ac.ArtifactError, KeyError) as error:
        parser.exit(1, str(error) + chr(10))


if __name__ == "__main__":
    main()
