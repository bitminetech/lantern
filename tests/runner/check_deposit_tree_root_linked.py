#!/usr/bin/env python3
"""Check linked deposit-tree-root bytes and direct-call targets against pinned images."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

import artifact_common as ac
import proof_registration as registration

ROOT_FUNCTION = "lantern_deposit_tree_root"
HASH_PAIR = "lantern_e1_hash2"
SHA256 = "crypto_sha256"
TEXT_NAMES = {"linux": ".text", "macos": "__text", "windows": ".text"}


def llvm(tool, *args):
    return subprocess.run([tool, *map(str, args)], check=True, text=True, capture_output=True).stdout


def symbols(path, nm):
    found = {}
    for line in llvm(nm, "--defined-only", "--print-size", path).splitlines():
        fields = line.split()
        if len(fields) == 4 and fields[2] in ("T", "t"):
            address = int(fields[0], 16)
            found.setdefault(fields[3].removeprefix("_"), set()).add(address)
    return found


def section_reader(path, os_name, objdump):
    # llvm-objdump separates the hex groups from the decoded ASCII with two spaces.
    # Use section virtual addresses so this also works for PIE and image rebasing.
    text_data = llvm(objdump, "--full-contents", f"--section={TEXT_NAMES[os_name]}", path)
    base = None
    data = bytearray()
    for line in text_data.splitlines():
        match = re.match(r"^\s+([0-9a-f]+) ((?:[0-9a-f]{2,8} ?)+?)(?:  |$)", line)
        if not match:
            continue
        address = int(match[1], 16)
        if base is None:
            base = address
        ac.require(address == base + len(data), f"{path}: non-contiguous code section")
        data.extend(bytes.fromhex(match[2]))
    ac.require(base is not None and data, f"{path}: missing code section bytes")

    def read(address, size):
        return ac.chunk(data, address - base, size)

    return read


def signed(value, width):
    sign = 1 << (width - 1)
    return (value ^ sign) - sign


def relocation_disp(isa, kind, data, off):
    """Return the decoded signed displacement and the immutable instruction bits."""
    word = int.from_bytes(ac.chunk(data, off, 4), "little")
    if isa == "x86_64" and kind == "rel32":
        ac.require(off > 0 and data[off - 1] == 0xE8, "expected x86-64 CALL rel32")
        return signed(word, 32) + 4, 0, 4
    if isa == "arm64" and kind == "call":
        ac.require(word >> 26 == 0x25, "expected ARM64 BL")
        return signed(word & 0x3FFFFFF, 26) * 4, word & 0xFC000000, 4
    if isa == "riscv64" and kind == "R_RISCV_CALL_PLT":
        second = int.from_bytes(ac.chunk(data, off + 4, 4), "little")
        ac.require(word & 0xFFF == 0x097 and second & 0xFFFFF == 0x080E7,
                   "expected RISC-V AUIPC ra / JALR ra, ra (link with --no-relax)")
        disp = signed(word & 0xFFFFF000, 32) + signed(second >> 20, 12)
        fixed_words = (word & 0xFFF) | (second & 0xFFFFF) << 32
        return disp, fixed_words, 8
    if isa == "riscv64" and kind == "R_RISCV_BRANCH":
        ac.require(word & 0x7F == 0x63, "expected RISC-V conditional branch")
        imm = ((word >> 31) << 12 | (word >> 7 & 1) << 11 |
               (word >> 25 & 63) << 5 | (word >> 8 & 15) << 1)
        return signed(imm, 13), word & 0x01FFF07F, 4
    raise ac.ArtifactError(f"unsupported {isa} linked relocation {kind}")


def model_image(root, fn, isa, os_name, preset):
    path = ac.lean_image_path(root, isa, fn)
    name, _, images, relocations, variants = ac.parse_lean_image(path, isa)
    matches = [index for os_variant, preset_variant, fork, index in variants
               if os_variant in (None, os_name) and preset_variant == preset and fork is None]
    ac.require(name == fn and len(matches) == 1, f"{path}: expected one {os_name}/{preset} image")
    return path, images[matches[0]], relocations[matches[0]]


def compare_function(root, fn, isa, os_name, preset, read, bases):
    path, image, relocations = model_image(root, fn, isa, os_name, preset)
    base = bases[fn]
    actual = bytearray(read(base, len(image)))
    expected = bytearray(image)
    calls = []
    for offset, target, kind in relocations:
        disp, bits, size = relocation_disp(isa, kind, actual, offset)
        _, expected_bits, _ = relocation_disp(isa, kind, expected, offset)
        destination = base + offset + disp
        if target.startswith(".local+"):
            expected_destination = base + int(target.split("+", 1)[1], 16)
        else:
            ac.require(target in bases, f"{fn}+0x{offset:x}: unknown call target {target}")
            expected_destination = bases[target]
            calls.append(target)
        ac.require(destination == expected_destination,
                   f"{fn}+0x{offset:x}: target 0x{destination:x}, expected 0x{expected_destination:x}")
        actual[offset:offset + size] = bits.to_bytes(size, "little")
        expected[offset:offset + size] = expected_bits.to_bytes(size, "little")
    expected_calls = [HASH_PAIR] * 3 if fn == ROOT_FUNCTION else [SHA256]
    ac.require(calls == expected_calls, f"{fn}: unexpected direct callees {calls}")
    ac.require(actual == expected, f"{fn}: linked instruction bytes differ from {path.name}")
    return len(image)


def sha_model_image(isa):
    # The modeled image includes SHA-256 instructions, alignment, K and H0.
    layout = {
        "x86_64": ("X86SHA256Image.lean", "image : Array UInt8", 1),
        "arm64": ("ARM64SHA256Image.lean", "imageWords : Array (BitVec 32)", 4),
        "riscv64": ("RISCV64SHA256Image.lean", "image : Array UInt8", 1),
    }
    filename, signature, width = layout[isa]
    image = ac.ROOT / "build/bridge/crypto/Models" / filename
    decl = re.search(r"(?ms)^def " + re.escape(signature) + r" := #\[(.*?)^\]", image.read_text())
    ac.require(decl is not None, f"{image}: missing linked SHA-256 image")
    words = re.findall(r"0x([a-f0-9]{" + str(2 * width) + r"})(?:#32)?", decl[1])
    ac.require(words, f"{image}: empty linked SHA-256 image")
    return b"".join(int(word, 16).to_bytes(width, "little") for word in words)


def check_sha256(args, isa, read, base):
    external = registration.external_callees(registration.load(ac.ROOT), isa)[SHA256]
    dependency = args.build / args.target / external["object_relpath"]
    digest = hashlib.sha256(dependency.read_bytes()).hexdigest()
    ac.require(digest == external["object_sha256"][args.target], "external SHA-256 object differs from pin")

    expected = sha_model_image(isa)
    actual = read(base, len(expected))
    if actual != expected:
        first_difference = next(offset for offset, (actual_byte, expected_byte) in enumerate(zip(actual, expected))
                                if actual_byte != expected_byte)
        raise ac.ArtifactError(f"linked SHA-256 bytes differ from the pinned Lean image at +0x{first_difference:x}")
    return len(expected)


def check_linked(args):
    os_name, isa = args.target.split("-", 1)
    root = ac.ROOT
    linked_symbols = symbols(args.binary, args.nm)
    bases = {}
    for name in (ROOT_FUNCTION, SHA256):
        addresses = linked_symbols.get(name, set())
        ac.require(len(addresses) == 1, f"{args.binary}: no unique definition for {name}")
        bases[name] = next(iter(addresses))
    read = section_reader(args.binary, os_name, args.objdump)

    # Resolve the caller's local symbol from its first call. The production
    # binary can also contain an LX copy with the same local name, and the
    # native Mach-O linker may discard local names.
    _, root_image, relocs = model_image(root, ROOT_FUNCTION, isa, os_name, args.preset)
    offset, _, kind = next(reloc for reloc in relocs if reloc[1] == HASH_PAIR)
    root_bytes = read(bases[ROOT_FUNCTION], len(root_image))
    disp, _, _ = relocation_disp(isa, kind, root_bytes, offset)
    bases[HASH_PAIR] = bases[ROOT_FUNCTION] + offset + disp
    hash_addresses = linked_symbols.get(HASH_PAIR, set())
    ac.require((os_name == "macos" and not hash_addresses) or bases[HASH_PAIR] in hash_addresses,
               f"{args.binary}: first call does not resolve to {HASH_PAIR}")
    root_size = compare_function(root, ROOT_FUNCTION, isa, os_name, args.preset, read, bases)
    e1_size = compare_function(root, HASH_PAIR, isa, os_name, args.preset, read, bases)
    ac.require(bases[ROOT_FUNCTION] + root_size <= bases[HASH_PAIR] and
               bases[HASH_PAIR] + e1_size <= bases[SHA256], "unexpected linked code ordering")

    root_base = bases[ROOT_FUNCTION]
    e1_offset = bases[HASH_PAIR] - root_base
    sha_offset = bases[SHA256] - root_base
    if isa == "arm64":
        # The root proof fixes E1 at +224 and parameterizes the E1 BL at +84.
        e1_bl_disp = sha_offset - e1_offset - 84
        ac.require(root_base % 4 == 0 and e1_offset == 224 and
                   12 <= e1_bl_disp < 2**27 and e1_bl_disp % 4 == 0,
                   "ARM64 linked placement falls outside the deposit-root proof")
    if isa == "riscv64":
        # The root's final C.JR is four-byte aligned. Sail's instruction fetch
        # also reads the first two alignment bytes following the function.
        alignment = bytes.fromhex("13000000130000000100")
        root_end = root_base + root_size
        ac.require(e1_offset == 208 and bases[HASH_PAIR] - root_end == len(alignment) and
                   read(root_end, len(alignment)) == alignment,
                   "unexpected RV64 alignment bytes between the root and hash pair")
        ac.require(root_base % 8 == 0 and sha_offset % 8 == 0 and
                   320 <= sha_offset and sha_offset - (208 + 98) < 0x7FFFF800,
                   "RV64 linked placement falls outside the deposit-root model")

    sha_size = check_sha256(args, isa, read, bases[SHA256])
    offsets = {"e1_offset": e1_offset, "sha256_offset": sha_offset}
    for option, expected in (("e1_offset", args.e1_offset), ("sha256_offset", args.sha256_offset)):
        ac.require(expected is None or expected == offsets[option],
                   f"{option}: linked {offsets[option]}, model requires {expected}")
    return {"binary": str(args.binary), "sha256": hashlib.sha256(args.binary.read_bytes()).hexdigest(),
            "target": args.target, "preset": args.preset,
            "minimum_text_span": offsets["sha256_offset"] + sha_size, **offsets}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--target", choices=sorted(f"{os_name}-{isa}" for isa, oses in ac.OSES.items() for os_name in oses),
                        required=True)
    parser.add_argument("--preset", choices=ac.PRESETS, required=True)
    parser.add_argument("--build", type=Path, default=ac.ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--e1-offset", type=lambda value: int(value, 0))
    parser.add_argument("--sha256-offset", type=lambda value: int(value, 0))
    try:
        print(json.dumps(check_linked(parser.parse_args()), indent=2))
    except (ac.ArtifactError, OSError, KeyError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
