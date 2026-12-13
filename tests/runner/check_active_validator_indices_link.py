#!/usr/bin/env python3
"""Certify the linked active-index caller and its leaf against the proof images."""

import argparse
import hashlib
import json
import re
import struct
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac  # noqa: E402

FUNCTION = "lantern_get_active_validator_indices"
CALLEE = "lantern_is_active_validator"
FORKS = ("phase0", "altair", "bellatrix", "capella", "deneb", "electra", "fulu", "gloas")


def executable_mappings(data, os_name, isa):
    """The executable, file-backed virtual address ranges and their file offsets."""
    if os_name == "linux":
        ac.require(data[:6] == b"\x7fELF\x02\x01", "expected little-endian ELF64")
        machine = {"x86_64": 62, "arm64": 183, "riscv64": 243}[isa]
        ac.require(struct.unpack_from("<HH", data, 16) == (2, machine), "expected static ELF executable")
        start, = struct.unpack_from("<Q", data, 32)
        size, count = struct.unpack_from("<HH", data, 54)
        for index in range(count):
            kind, flags, offset, address, _, length = struct.unpack_from("<IIQQQQ", data, start + size * index)
            if kind == 1 and flags == 5:
                yield address, length, offset
    elif os_name == "windows":
        start, = struct.unpack_from("<I", data, 60)
        ac.require(data[:2] == b"MZ" and data[start:start + 4] == b"PE\0\0", "expected PE32+")
        machine, count, _, _, _, size, _ = struct.unpack_from("<HHIIIHH", data, start + 4)
        ac.require(machine == {"x86_64": 0x8664, "arm64": 0xaa64}[isa], "wrong PE machine")
        optional = start + 24
        ac.require(struct.unpack_from("<H", data, optional)[0] == 0x20b, "expected PE32+ optional header")
        base, = struct.unpack_from("<Q", data, optional + 24)
        for index in range(count):
            _, vsize, address, length, offset, _, _, _, _, flags = struct.unpack_from(
                "<8sIIIIIIHHI", data, optional + size + 40 * index
            )
            if flags & 0xe0000000 == 0x60000000:
                yield base + address, min(vsize, length), offset
    else:
        magic, cpu, _, kind, count = struct.unpack_from("<5I", data)
        ac.require(magic == 0xfeedfacf and kind == 2, "expected 64-bit Mach-O executable")
        ac.require(cpu == {"x86_64": 0x01000007, "arm64": 0x0100000c}[isa], "wrong Mach-O CPU")
        offset = 32
        for _ in range(count):
            command, size = struct.unpack_from("<II", data, offset)
            if command == 0x19:
                _, address, _, fileoff, length, _, protections = struct.unpack_from("<16sQQQQII", data, offset + 8)
                if protections == 5:
                    yield address, length, fileoff
            offset += size


def linked_symbols(path):
    lines = subprocess.check_output(["llvm-nm", "--defined-only", str(path)], text=True)
    symbols = {}
    for line in lines.splitlines():
        match = re.fullmatch(r"([0-9a-fA-F]+)\s+[Tt]\s+_?(lantern_\w+)", line.strip())
        if match:
            address, name = match.groups()
            if any(name in (f"lantern_{fork}_get_active_validator_indices",
                            f"lantern_{fork}_is_active_validator") for fork in FORKS):
                ac.require(name not in symbols, f"duplicate linked symbol {name}")
                symbols[name] = int(address, 16)
    return symbols


def expected_variant(isa, name, os_name, preset, fork):
    model = ac.lean_image_path(ac.ROOT, isa, name)
    _, _, byte_map, reloc_map, variants = ac.parse_lean_image(model, isa)
    numbers = [n for o, p, f, n in variants if o in (None, os_name) and p == preset and f in (None, fork)]
    ac.require(len(numbers) == 1, f"ambiguous Lean image for {isa} {name} {os_name} {preset} {fork}")
    index = numbers[0]
    return byte_map[index], reloc_map[index]


def bitvecs(values, width):
    return "[" + ", ".join(f"0x{v:x}#{width}" for v in values) + "]"


def uint8s(data):
    return "[" + ", ".join(f"0x{byte:02x}" for byte in data) + "]"


def words(data):
    return [word for (word,) in struct.iter_unpack("<I", data)]


def cert_step(isa, preset, base, dest, caller, callee, relocations, in_sail_ram):
    [(offset, _, _)] = [r for r in relocations if r[1] == CALLEE]
    p = f"Lantern.Models.Preset.{preset}"
    if isa == "x86_64":
        ac.require(offset == 93 and caller[offset - 1] == 0xe8, "expected rel32 CALL")
        displacement, = struct.unpack_from("<i", caller, offset)
        ac.require(base + offset + 4 + displacement == dest, "linked call target differs")
        ac.require(max(base + len(caller), dest + len(callee)) < 2**47, "noncanonical image")
        disp = f"0x{displacement % 2**64:x}#64"
        return (
            f"example : 0x{base:x}#64 + 97#64 + {disp} = 0x{dest:x}#64 := by decide\n"
            f"example : (({disp}).setWidth 32).signExtend 64 = {disp} := by decide\n"
            f"example : (linkedBytes {p} {disp}).data.toList = "
            f"{uint8s(caller)} := by decide\n"
            f"example : Lantern.X86_64.{CALLEE}.bytes.data.toList = {uint8s(callee)} := by decide\n"
        )
    if isa == "arm64":
        immediate, = struct.unpack_from("<I", caller, offset)
        ac.require(immediate >> 26 == 37, "expected linked BL")
        displacement = ((immediate & 0x1ffffff) - (immediate & 0x2000000)) * 4
        ac.require(base + offset + displacement == dest, "linked BL target differs")
        ac.require(base % 4 == 0 and dest % 4 == 0, "unaligned ARM64 image")
        return (
            f"example : linkedWords {p} 0x{base:x}#64 0x{dest:x}#64 = {bitvecs(words(caller), 32)} := by decide\n"
            f"example : CallReach 0x{base+offset:x}#64 0x{dest:x}#64 := by unfold CallReach; decide\n"
            f"example : Lantern.ARM64.{CALLEE}.imageWords = {bitvecs(words(callee), 32)} := by decide\n"
        )
    auipc, jalr = struct.unpack_from("<II", caller, offset)
    ac.require(auipc & 0xfff == 0x97 and jalr & 0xfffff == 0x80e7, "expected unrelaxed AUIPC/JALR")
    signed_hi = (auipc & 0x7ffff000) - (auipc & 0x80000000)
    signed_lo = ((jalr >> 20) & 0x7ff) - ((jalr >> 20) & 0x800)
    ac.require(base + offset + signed_hi + signed_lo == dest, "linked AUIPC/JALR target differs")
    ac.require(base % 4 == 0 and dest % 4 == 0, "unaligned RISC-V image")
    hi, lo = auipc >> 12, jalr >> 20
    reach = (
        f"example : (0x{base:x}#64 + BitVec.ofNat 64 (relocOff {p})) + "
        f"(0x{hi:x}#20 +++ 0#12).signExtend 64 + (0x{lo:x}#12).signExtend 64 = "
        f"0x{dest:x}#64 := by decide\n"
    )
    if in_sail_ram:
        ram = "Lantern.Proofs.RISCV64.SailData.RAMWindow"
        reach += (
            f"example : {ram} 0x{base:x}#64 (fetchTextBytes {p}) := by unfold {ram}; decide\n"
            f"example : {ram} 0x{dest:x}#64 calleeTextBytes := by unfold {ram}; decide\n"
        )
    return reach + (
        f"example : (List.range {len(caller)}).map (linkedByte {p} 0x{hi:x}#20 0x{lo:x}#12) = "
        f"{bitvecs(caller, 8)} := by decide\n"
        f"example : (List.range {len(callee)}).map calleeByte = {bitvecs(callee, 8)} := by decide\n"
    )


def validate(directory, targets, production):
    checks = {}
    report = []
    images = []
    for target in targets:
        for preset in ("mainnet", "minimal"):
            name = preset + (".exe" if target.startswith("windows-") else "")
            images.append((target, preset, directory / target / name, False))
    for target, build in production:
        for preset in ("mainnet", "minimal"):
            name = f"lantern-{preset}" + (".exe" if target.startswith("windows-") else "")
            images.append((target, preset, build / name, True))

    for target, preset, path, is_production in images:
        os_name, isa = target.split("-")
        data = path.read_bytes()
        digest = hashlib.sha256(data).hexdigest()
        mappings = list(executable_mappings(data, os_name, isa))
        symbols = linked_symbols(path)

        def read(address, size):
            file_ranges = [offset + address - start for start, length, offset in mappings
                           if start <= address and address + size <= start + length]
            ac.require(len(file_ranges) == 1, f"{path}: ambiguous executable address {address:#x}")
            return ac.chunk(data, file_ranges[0], size)

        for fork in FORKS:
            prefix = f"lantern_{fork}_"
            base = symbols[prefix + "get_active_validator_indices"]
            dest = symbols[prefix + "is_active_validator"]
            image, relocations = expected_variant(isa, FUNCTION, os_name, preset, fork)
            callee_image, callee_relocs = expected_variant(isa, CALLEE, os_name, preset, fork)
            fetch_size = len(image)
            record = {"target": target, "preset": preset, "fork": fork,
                      "kind": "production" if is_production else "vector",
                      "caller_va": hex(base), "callee_va": hex(dest),
                      "binary_sha256": digest}
            if isa == "riscv64":
                ac.require(callee_relocs == [(8, ".local+0x10", "R_RISCV_BRANCH")],
                           "unexpected relocation in the active-validator leaf")
                fetch_size += 2
                read(base, fetch_size)
                in_sail_ram = (min(base, dest) >= 0x80000000 and
                               max(base + fetch_size, dest + len(callee_image)) <= 0x100000000)
                ac.require(in_sail_ram or is_production, "RISC-V test image falls outside the Sail RAM window")
                record["text_in_sail_ram_window"] = in_sail_ram
            ac.require(base + fetch_size <= dest or dest + len(callee_image) <= base, "overlapping text")
            caller, callee = read(base, len(image)), read(dest, len(callee_image))
            if isa != "riscv64":
                ac.require(not callee_relocs and callee == callee_image,
                           "linked leaf differs from the registered image")
            try:
                claim = cert_step(isa, preset, base, dest, caller, callee,
                                  relocations, record.get("text_in_sail_ram_window"))
            except ac.ArtifactError as exc:
                raise ac.ArtifactError(f"{path} {fork}: {exc}") from exc
            checks.setdefault(isa, []).append(claim)
            report.append(record)
    for isa, claims in checks.items():
        ns = isa.upper()
        proof_ns = "Lantern" if isa == "riscv64" else "Lantern.Proofs"
        certificate = directory / f"Linked{ns}.lean"
        certificate.write_text(
            f"import LanternProofs.{ns}.{FUNCTION}.Equal\n\n"
            f"set_option maxRecDepth 8192\n\nopen {proof_ns}.{ns}.{FUNCTION}\n\n"
            + "\n".join(dict.fromkeys(claims)),
            encoding="utf-8",
        )
        subprocess.run(["lake", "env", "lean", str(certificate)], stdout=sys.stderr, check=True)
    print(json.dumps({"passed": True, "linked_variants": len(report), "records": report}, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("vector_directory", type=Path)
    parser.add_argument("targets", nargs="+")
    parser.add_argument("--production", action="append", default=[], metavar="TARGET=DIRECTORY",
                        help="also certify the two production binaries under DIRECTORY")
    arguments = parser.parse_args()
    production = []
    for arg in arguments.production:
        target, equals, path = arg.partition("=")
        if not equals or not path or target not in arguments.targets:
            parser.error("--production requires a selected TARGET and a directory")
        production.append((target, Path(path)))
    validate(arguments.vector_directory, arguments.targets, production)
