#!/usr/bin/env python3
"""Check every archived and linked lantern_zero implementation."""
import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

import artifact_common as ac
from check_active_validator_indices_link import executable_mappings, expected_variant
from check_deposit_tree_root_linked import relocation_disp, signed
from check_get_seed_linked import profiles
from check_sha256_short_linked import symbol_addresses

FUNCTION = "lantern_zero"
MEMBERS = {"common.o", "app.o", *(fork + ".o" for fork in ac.FORKS)}
TARGETS = [f"{os_name}-{isa}" for isa, oses in ac.OSES.items() for os_name in oses]


@cache
def modeled_image(isa, os_name, preset):
    return expected_variant(isa, FUNCTION, os_name, preset, None)


def bind_archive(path, isa, os_name, preset):
    expected, relocations = modeled_image(isa, os_name, preset)
    archive = ac.parse_archive(path.read_bytes())
    found = set()
    prefixes = set()
    for name, data in archive.items():
        if name not in MEMBERS:
            continue
        obj = ac.parse_object(data, os_name, isa)
        body = ac.normalize_slice(obj, FUNCTION, relocations, len(expected))
        ac.require(body.bytes == expected and body.relocations == relocations,
                   f"{path}({name}): {FUNCTION} differs from its proved object image")
        prefix = obj.text[:obj.functions[FUNCTION].offset]
        prefixes.add(prefix)
        found.add(name)
    ac.require(found == MEMBERS and len(prefixes) == 1,
               f"{path}: incomplete or inconsistent zero-bearing object membership")
    return prefixes.pop()


def branch(isa, kind, data, offset):
    if kind not in {"R_RISCV_RVC_BRANCH", "R_RISCV_RVC_JUMP"}:
        return relocation_disp(isa, kind, data, offset)
    half = int.from_bytes(ac.chunk(data, offset, 2), "little")
    if half & 0xE003 in (0xC001, 0xE001):
        displacement = ((half >> 12 & 1) << 8 | (half >> 10 & 3) << 3
                        | (half >> 5 & 3) << 6 | (half >> 3 & 3) << 1 | (half >> 2 & 1) << 5)
        return signed(displacement, 9), half & 0xE383, 2
    ac.require(half & 0xE003 == 0xA001, f"unrecognized compressed transfer {half:#x}")
    displacement = ((half >> 12 & 1) << 11 | (half >> 11 & 1) << 4 | (half >> 9 & 3) << 8
                    | (half >> 8 & 1) << 10 | (half >> 7 & 1) << 6 | (half >> 6 & 1) << 7
                    | (half >> 3 & 7) << 1 | (half >> 2 & 1) << 5)
    return signed(displacement, 12), half & 0xE003, 2


def bind_body(isa, image, relocations, code, entry):
    fixed = bytearray(code)
    source = bytearray(image)
    transfers = []
    for offset, target, kind in relocations:
        ac.require(isa == "riscv64" and target.startswith(".local+"),
                   f"unexpected relocation {kind} at {offset:#x}")
        displacement, bits, size = branch(isa, kind, code, offset)
        _, raw_bits, raw_size = branch(isa, kind, image, offset)
        target_offset = offset + displacement
        ac.require(size == raw_size and target_offset == int(target.removeprefix(".local+"), 16)
                   and 0 <= target_offset < len(image), f"wrong linked transfer at {entry + offset:#x}")
        fixed[offset:offset + size] = bits.to_bytes(size, "little")
        source[offset:offset + size] = raw_bits.to_bytes(size, "little")
        transfers.append(dict(site=entry + offset, target=entry + target_offset,
                              instruction=code[offset:offset + size].hex()))
    ac.require(fixed == source, f"unmodeled linked instructions at {entry:#x}")
    return transfers


def bind_product(path, target, preset, prefix, nm):
    os_name, isa = target.split("-", 1)
    source, relocations = modeled_image(isa, os_name, preset)
    data = path.read_bytes()
    maps = list(executable_mappings(data, os_name, isa))
    entries = symbol_addresses(path, nm).get(FUNCTION, set())
    if os_name == "macos":
        ac.require(not relocations, f"{path}: unexpected Mach-O relocation")
        # Apple ld omits local function symbols. Each complete object contributes
        # the same initial lantern_copy, its alignment bytes, then lantern_zero.
        pattern = prefix + source
        identified = set()
        for start, extent, file_offset in maps:
            segment = data[file_offset:file_offset + extent]
            pos = segment.find(pattern)
            while pos >= 0:
                leaf = start + pos + len(prefix)
                if leaf % (16 if isa == "x86_64" else 4) == 0:
                    identified.add(leaf)
                pos = segment.find(pattern, pos + 1)
        ac.require(not entries or entries == identified, f"{path}: symbol and object prefix disagree")
        entries = identified

    application = path.name.startswith("lantern-")
    expected_copies = len(MEMBERS) * (1 if isa == "riscv64" else 2) if application else len(MEMBERS) - 1
    ac.require(len(entries) == expected_copies,
               f"{path}: expected {expected_copies} zero-bearing objects, found {len(entries)}")
    bindings = []
    for address in sorted(entries):
        offsets = [file_offset + address - start for start, extent, file_offset in maps
                   if start <= address and address + len(source) <= start + extent]
        ac.require(len(offsets) == 1, f"{path}: expected one executable mapping for {address:#x}")
        offset = offsets[0]
        body = ac.chunk(data, offset, len(source))
        transfers = bind_body(isa, source, relocations, body, address)
        record = dict(entry=address, file_offset=offset, bytes=body.hex(), branches=transfers)
        if isa == "riscv64":
            bias = 0 if address >= 0x80000000 else 0x80000000
            ac.require(address % 4 == 0 and 0x80000000 <= address + bias <= 0x100000000 - len(body),
                       f"{path}: linked leaf cannot be placed in Sail RAM")
            record.update(sail_bias=bias, sail_entry=address + bias)
        else:
            ac.require(isa != "arm64" or address % 4 == 0, f"{path}: unaligned ARM64 entry")
            ac.require(isa != "x86_64" or address + len(body) <= 2**47,
                       f"{path}: noncanonical x86-64 entry")
        bindings.append(record)
    return dict(path=str(path), target=target, preset=preset, sha256=hashlib.sha256(data).hexdigest(),
                executable_mappings=maps, bindings=bindings)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--directory", type=Path)
    parser.add_argument("--bodies", type=Path)
    parser.add_argument("--nm", default="llvm-nm")
    args = parser.parse_args()
    os_name, isa = args.target.split("-", 1)
    directory = args.directory or ac.ROOT / "build" / args.target
    prefixes = {}
    for preset in ac.PRESETS:
        variants = ("",) if isa == "riscv64" else ("", "-lx")
        for variant in variants:
            archive = directory / f"liblantern-{preset}{variant}.a"
            prefix = bind_archive(archive, isa, os_name, preset)
            ac.require(prefix == prefixes.setdefault(preset, prefix), f"{archive}: unexpected object prefix")
    bodies = {}
    for path, preset, _ in profiles(directory, args.target):
        record = bind_product(path, args.target, preset, prefixes[preset], args.nm)
        print(json.dumps(record))
        for binding in record["bindings"]:
            body = bytes.fromhex(binding["bytes"])
            ac.require(body == bodies.setdefault(preset, body), f"{path}: divergent linked leaf")
    if args.bodies:
        args.bodies.mkdir(parents=True, exist_ok=True)
        for preset, body in bodies.items():
            (args.bodies / f"zero-{preset}.bin").write_bytes(body)


if __name__ == "__main__":
    main()
