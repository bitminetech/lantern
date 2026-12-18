#!/usr/bin/env python3
"""Bind the short SHA wrapper and its direct callee to linked executable bytes."""

import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
import proof_registration as registration

FN = "lantern_sha256_short"
SHA = "crypto_sha256"
SERIAL = "crypto_sr_sha256"


def executable_text(path, os_name, isa):
    """Return virtual address and file bytes for the executable text section."""
    data = path.read_bytes()
    if os_name == "linux":
        machine = {"x86_64": 62, "arm64": 183, "riscv64": 243}[isa]
        ac.require(data[:7] == b"\x7fELF\x02\x01\x01" and
                   ac.unpack("<HH", data, 16) in ((2, machine), (3, machine)), f"{path}: ELF executable")
        phoff, shoff = ac.unpack("<QQ", data, 32)
        phsize, phnum, shsize, shnum, shstr = ac.unpack("<5H", data, 54)
        ac.require((phsize, shsize) == (56, 64) and shstr < shnum, f"{path}: ELF tables")
        sections = [ac.unpack("<IIQQQQIIQQ", data, shoff + index * shsize) for index in range(shnum)]
        table = ac.chunk(data, sections[shstr][4], sections[shstr][5])
        for name, _, flags, addr, off, size, *_ in sections:
            if ac.cstring(table, name) != ".text":
                continue
            ac.require(flags & 6 == 6, f"{path}: .text not executable")
            for i in range(phnum):
                tp, perm, fileoff, vmaddr, _, filesz, _, _ = ac.unpack("<II6Q", data, phoff + i * phsize)
                if tp == 1 and perm & 1 and vmaddr <= addr and addr + size <= vmaddr + filesz:
                    ac.require(off == fileoff + addr - vmaddr, f"{path}: .text segment file range")
                    return addr, ac.chunk(data, off, size)
    elif os_name == "windows":
        ac.require(data[:2] == b"MZ", f"{path}: DOS header")
        peoff, = ac.unpack("<I", data, 0x3C)
        ac.require(ac.chunk(data, peoff, 4) == b"PE\0\0", f"{path}: PE header")
        machine, nsects, _, _, _, opts, _ = ac.unpack("<HHIIIHH", data, peoff + 4)
        ac.require(machine == {"x86_64": 0x8664, "arm64": 0xAA64}[isa], f"{path}: PE machine")
        opt = peoff + 24
        ac.require(ac.unpack("<H", data, opt) == (0x20B,), f"{path}: PE32+")
        imagebase, = ac.unpack("<Q", data, opt + 24)
        for i in range(nsects):
            name, vsize, rva, rawsize, off, *_, flags = ac.unpack("<8s6I2HI", data, opt + opts + i * 40)
            if name.rstrip(b"\0") == b".text":
                ac.require(flags & 0x20000000, f"{path}: .text not executable")
                return imagebase + rva, ac.chunk(data, off, min(vsize, rawsize))
    else:
        magic, cpu, _, filetype, ncmds, *_ = ac.unpack("<8I", data, 0)
        ac.require(magic == 0xFEEDFACF and filetype == 2 and
                   cpu == {"x86_64": 0x1000007, "arm64": 0x100000C}[isa], f"{path}: Mach-O executable")
        off = 32
        for _ in range(ncmds):
            cmd, cmdsize = ac.unpack("<II", data, off)
            if cmd == 0x19:  # LC_SEGMENT_64
                seg, vmaddr, _, fileoff, filesz, _, prot, nsects, _ = ac.unpack("<16s4Q4I", data, off + 8)
                if seg.rstrip(b"\0") == b"__TEXT" and prot & 4:
                    for i in range(nsects):
                        name, _, addr, size, soff, *_ = ac.unpack("<16s16sQQ8I", data, off + 72 + i * 80)
                        if name.rstrip(b"\0") != b"__text":
                            continue
                        ac.require(vmaddr <= addr <= addr + size <= vmaddr + filesz and
                                   soff == fileoff + addr - vmaddr, f"{path}: __text segment file range")
                        return addr, ac.chunk(data, soff, size)
            off += cmdsize
    raise ac.ArtifactError(f"{path}: executable text mapping missing")


def symbol_addresses(path, nm):
    output = subprocess.run([nm, "--defined-only", str(path)], check=True,
                            capture_output=True, text=True).stdout
    result = {}
    for line in output.splitlines():
        row = line.split()
        if len(row) == 3 and row[1] in ("T", "t"):
            result.setdefault(row[2].removeprefix("_"), set()).add(int(row[0], 16))
    return result


def patched_body(image, isa, caller, callee):
    offset = callee - caller
    ac.require(offset >= len(image), f"SHA callee precedes or overlaps caller, Δ={offset:#x}")
    out = bytearray(image)
    if isa == "x86_64":
        if not -2**31 <= offset - 59 < 2**31:
            raise ac.ArtifactError("CALL rel32 cannot reach the SHA callee")
        struct.pack_into("<i", out, 55, offset - 59)
    elif isa == "arm64":
        disp = offset - 68
        ac.require(disp % 4 == 0 and 0 <= disp < 2**27, "BL cannot reach the SHA callee")
        struct.pack_into("<I", out, 68, 0x94000000 | (disp // 4))
    else:
        ac.require(offset >= 64 and caller % 8 == 0 and callee % 8 == 0,
                   "RV64 wrapper and SHA placement")
        disp = offset - 44
        high = (disp + 2048) // 4096
        low = disp - high * 4096
        ac.require(high < 2**19, "AUIPC/JALR cannot reach the SHA callee")
        struct.pack_into("<H", out, 22, 0xc989)
        struct.pack_into("<II", out, 44, (high << 12) | 0x97, ((low & 0xfff) << 20) | 0x80e7)
    return bytes(out)


@cache
def model_callee(root, build, target, os_name, isa, accelerated):
    registration_entry = registration.external_callees(registration.load(root), isa)[SHA]
    dep_name = registration_entry["object_relpath"]
    if accelerated:
        dep_name = dep_name.replace("sha256.o", "sha256x.o")
    obj = (build / target / dep_name).read_bytes()
    if not accelerated:
        expected_hash = registration_entry["object_sha256"][target]
        ac.require(hashlib.sha256(obj).hexdigest() == expected_hash, f"{dep_name}: mismatched SHA pin")
    parsed = ac.parse_object(obj, os_name, isa)
    offset = parsed.text_labels.get(SHA, parsed.text_labels.get("_" + SHA))
    ac.require(offset == 0, f"{dep_name}: expected SHA entry at its text start")
    if accelerated:
        return parsed.text
    model = {"riscv64": "RISCV64", "x86_64": "X86", "arm64": "ARM64"}[isa] + "SHA256Image.lean"
    path = f"lean/Models/{model}"
    pin = registration.load_scope(root)["external_deps"]["asm-crypto"]
    checkout = build / "deps/asm-crypto"
    text = subprocess.run(["git", "-C", str(checkout), "show", f"{pin}:{path}"],
                          check=True, capture_output=True, text=True).stdout
    declaration = "def imageWords : Array (BitVec 32) := #[" if isa == "arm64" else "def image : Array UInt8 := #["
    ac.require(declaration in text, f"{path}: missing pinned SHA image declaration")
    values = text.split(declaration, 1)[1].split("]", 1)[0]
    width = 4 if isa == "arm64" else 1
    result = b"".join(int(value, 16).to_bytes(width, "little") for value in re.findall(
        r"0x([0-9a-fA-F]{%d})" % (2 * width), values))
    ac.require(result, f"{path}: missing pinned SHA image bytes")
    return result


@cache
def seed_relocation_offset(build, target, preset, fork):
    os_name, isa = target.split("-", 1)
    image = ac.lean_image_path(ac.ROOT, isa, "lantern_get_seed")
    _, _, bodies, relocations, variants = ac.parse_lean_image(image, isa)
    indices = {index for os_variant, preset_variant, fork_variant, index in variants
               if os_variant in (None, os_name) and preset_variant == preset and fork_variant == fork}
    ac.require(len(indices) == 1, f"{image}: expected one image for {target}/{preset}/{fork}")
    index = next(iter(indices))
    object_path = ac.object_path(build, os_name, isa, preset, "fork", fork)
    obj = ac.parse_object(object_path.read_bytes(), os_name, isa)
    # normalize_slice decodes inline local CALL/BL operands against the actual
    # local target when an assembler has already resolved its relocation.
    actual = ac.normalize_slice(obj, "lantern_get_seed", relocations[index], len(bodies[index]))
    ac.require(actual.bytes == bodies[index] and actual.relocations == relocations[index],
               f"{object_path}: get_seed disagrees with its registered image")
    offsets = [off for off, callee, _ in actual.relocations if callee == FN]
    ac.require(len(offsets) == 1, f"{object_path}: expected exactly one get_seed SHA relocation")
    return offsets[0]


def seed_call_target(isa, read, seed, relocation_offset):
    if isa == "x86_64":
        site = seed + relocation_offset - 1
        instruction = read(site, 5)
        ac.require(instruction[0] == 0xe8, f"{site:#x}: expected get_seed CALL rel32")
        displacement, = struct.unpack_from("<i", instruction, 1)
        return site + 5 + displacement
    site = seed + relocation_offset
    instruction, = struct.unpack("<I", read(site, 4))
    ac.require(instruction >> 26 == 0x25, f"{site:#x}: expected get_seed BL")
    immediate = instruction & 0x3ffffff
    return site + ((immediate ^ 0x2000000) - 0x2000000) * 4


def check(path, target, build, preset, nm, accelerated):
    os_name, isa = target.split("-", 1)
    root = ac.ROOT
    _, _, images, relocations, variants = ac.parse_lean_image(ac.lean_image_path(root, isa, FN), isa)
    indices = {index for os_variant, preset_variant, _, index in variants
               if os_variant in (None, os_name) and preset_variant == preset}
    ac.require(len(indices) == 1, f"{target} {preset}: expected one wrapper image across forks")
    index = next(iter(indices))
    image = images[index]
    callees = [callee for _, callee, _ in relocations[index] if not callee.startswith(".local+")]
    ac.require(callees == [SERIAL], "unexpected wrapper call graph")
    text_base, text = executable_text(path, os_name, isa)
    symbols = symbol_addresses(path, nm)

    def read(address, size):
        return ac.chunk(text, address - text_base, size)

    seen = set()
    report = []
    for namespace in ("", "lx_"):
        name = namespace + SERIAL
        sha_addrs = symbols.get(name, set())
        if namespace and not sha_addrs:
            continue
        ac.require(len(sha_addrs) == 1, f"{path}: expected one {name} symbol")
        callee = next(iter(sha_addrs))
        if isa == "riscv64" or not any(
            symbols.get(namespace + f"lantern_{fork}_get_seed") for fork in ac.FORKS
        ):
            wrappers = symbols.get(FN, set())
        else:
            wrappers = {seed_call_target(isa, read, seed, seed_relocation_offset(build, target, preset, fork))
                        for fork in ac.FORKS
                        for seed in symbols.get(namespace + f"lantern_{fork}_get_seed", ())}
        ac.require(wrappers and not seen & wrappers, f"{path}: missing or shared {namespace}{FN} entry")
        seen.update(wrappers)
        call_words = []
        for caller in sorted(wrappers):
            actual = read(caller, len(image))
            expected = patched_body(image, isa, caller, callee)
            ac.require(actual == expected, f"{path}: linked wrapper at {caller:#x} differs from its image")
            if isa == "riscv64":
                call_words.append(struct.unpack_from("<II", actual, 44))
        uses_accelerated = accelerated or bool(namespace)
        expected = model_callee(root, build, target, os_name, isa, False)
        actual = read(callee, len(expected))
        ac.require(actual == expected, f"{path}: linked callee at {callee:#x} differs from its image")
        binding = dict(callee=name, address=hex(callee), addresses=[hex(caller) for caller in sorted(wrappers)],
                       offsets=[callee - caller for caller in sorted(wrappers)],
                       sha_bytes_sha256=hashlib.sha256(actual).hexdigest(),
                       profile="accelerated" if uses_accelerated else "scalar")
        if call_words:
            binding["relocated_call_words"] = [[f"{word:08x}" for word in pair] for pair in call_words]
        report.append(binding)
    labeled = symbols.get(FN, set())
    ac.require(not labeled or labeled == seen, f"{path}: local wrappers and linked seed calls disagree")
    return dict(binary=str(path), target=target, preset=preset,
                binary_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                executable_text_vaddr=hex(text_base), executable_text_size=len(text), bindings=report)


def write_riscv_lean(output, results):
    """Generate kernel checks for the exact call words read from linked ELF files."""
    sites = {}
    for result in results:
        for binding in result["bindings"]:
            for offset, words in zip(binding["offsets"], binding["relocated_call_words"], strict=True):
                ac.require(sites.setdefault(offset, words) == words, f"inconsistent call at offset {offset:#x}")

    header = """import LanternProofs.RISCV64.lantern_sha256_short.Equal

open LeanRV64D
open LeanRV64D.Functions
open Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.RISCV64.lantern_sha256_short

#print axioms linkedCallDecodes
"""
    with output.open("w") as lean:
        lean.write(header)
        for i, (offset, (auipc, jalr)) in enumerate(sorted(sites.items())):
            # The proof's code span ends after the 0x540-byte scalar callee.
            size = offset + 0x540
            lean.write(f"""
theorem words_{i} :
    expectedWordAt {size} 44 = 0x{auipc}#32 ∧
    expectedWordAt {size} 48 = 0x{jalr}#32 := by decide

theorem reachable_{i} :
    shaOffset {size} % 8 = 0 ∧
    44#64 + callDisp {size} = BitVec.ofNat 64 {offset} := by decide

theorem decodes_{i} (state : SailMachine) (board : ScalarBoard state) :
    (ext_decode 0x{auipc}#32).run state = .ok (i2c {size}) state ∧
    (ext_decode 0x{jalr}#32).run state = .ok (i30 {size}) state := by
  simpa only [words_{i}.1, words_{i}.2] using linkedCallDecodes {size} state board
#print axioms decodes_{i}
""")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path, nargs="?")
    parser.add_argument("--directory", type=Path,
                        help="Check both native executables and every runner in a build target directory")
    parser.add_argument("--target", required=True, choices=sorted(f"{o}-{i}" for i, oses in ac.OSES.items() for o in oses))
    parser.add_argument("--preset", choices=ac.PRESETS)
    parser.add_argument("--build", type=Path, default=ac.ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--accelerated", action="store_true")
    parser.add_argument("--riscv-lean", type=Path, metavar="OUTPUT",
                        help="Write Lean checks for the relocated Linux RV64 call words")
    args = parser.parse_args()
    if bool(args.binary) == bool(args.directory):
        parser.error("supply either one binary or --directory")
    if args.directory and (args.preset or args.accelerated):
        parser.error("--directory checks each preset and feature profile automatically")
    if args.binary and args.preset is None:
        parser.error("a single binary requires --preset")
    if args.riscv_lean and args.target != "linux-riscv64":
        parser.error("--riscv-lean requires --target linux-riscv64")
    try:
        if args.binary:
            profiles = [(args.binary, args.preset, args.accelerated)]
        else:
            suffix = ".exe" if args.target.startswith("windows-") else ""
            variants = ("", "-bls-off") if args.target == "linux-riscv64" else (
                "", "-bls-off", "-sha", "-bls-off-sha")
            profiles = []
            for preset in ac.PRESETS:
                profiles.append((args.directory / f"lantern-{preset}{suffix}", preset, False))
                for fork in ac.FORKS:
                    for variant in variants:
                        runner = args.directory / f"runner-{preset}-{fork}{variant}{suffix}"
                        profiles.append((runner, preset, variant.endswith("-sha")))
        results = []
        for binary, preset, accelerated in profiles:
            result = check(binary, args.target, args.build, preset, args.nm, accelerated)
            if args.directory:
                bindings = result["bindings"]
                has_lx = args.target != "linux-riscv64" and binary.name.startswith("lantern-")
                ac.require(len(bindings) == (2 if has_lx else 1), f"{binary}: SHA profile count")
                for binding in bindings:
                    ac.require(len(binding["addresses"]) == len(ac.FORKS),
                               f"{binary}: incomplete fork SHA wrapper coverage")
            print(json.dumps(result))
            results.append(result)
        if args.riscv_lean:
            write_riscv_lean(args.riscv_lean, results)
    except (ac.ArtifactError, OSError, KeyError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()

