#!/usr/bin/env python3
"""Bind Bellatrix's all-zero leaf and its caller transfers in executable mappings."""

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
from check_active_validator_indices_link import executable_mappings, expected_variant
from check_deposit_tree_root_linked import relocation_disp, signed
from check_get_seed_linked import profiles
from check_sha256_short_linked import symbol_addresses


SYMBOL = "lantern_all_zero"
CALLERS = (("is_merge_transition_complete", "is_merge_transition_block", 4),
           ("is_merge_transition_block", "is_execution_enabled", 0))
TARGETS = [f"{os_name}-{isa}" for isa, oses in ac.OSES.items() for os_name in oses]


@cache
def modeled_image(isa, os_name, preset):
    return expected_variant(isa, SYMBOL, os_name, preset, "bellatrix")


def linked_body(isa, os_name, preset, entry, read):
    image, relocations = modeled_image(isa, os_name, preset)
    code = read(entry, len(image))
    fixed = bytearray(code)
    expected = bytearray(image)
    branches = []
    for offset, target, kind in relocations:
        ac.require(isa == "riscv64" and target.startswith(".local+"),
                   f"{SYMBOL}+{offset:#x}: unexpected relocation {kind} to {target}")
        if kind == "R_RISCV_JAL":
            word, = struct.unpack_from("<I", code, offset)
            raw, = struct.unpack_from("<I", image, offset)
            ac.require(word & 0xFFF == 0x6F, f"{SYMBOL}+{offset:#x}: expected JAL x0")
            immediate = ((word >> 31) << 20 | (word >> 12 & 0xFF) << 12
                         | (word >> 20 & 1) << 11 | (word >> 21 & 0x3FF) << 1)
            displacement, bits, model_bits, size = signed(immediate, 21), word & 0xFFF, raw & 0xFFF, 4
        else:
            displacement, bits, size = relocation_disp(isa, kind, code, offset)
            _, model_bits, _ = relocation_disp(isa, kind, image, offset)
        destination = offset + displacement
        ac.require(destination == int(target.removeprefix(".local+"), 16) and 0 <= destination < len(image),
                   f"{SYMBOL}+{offset:#x}: wrong signed transfer to {destination:#x}")
        fixed[offset:offset + size] = bits.to_bytes(size, "little")
        expected[offset:offset + size] = model_bits.to_bytes(size, "little")
        branches.append(dict(site=entry + offset, target=entry + destination, displacement=displacement,
                             instruction_bytes=code[offset:offset + size].hex()))
    ac.require(fixed == expected, f"{SYMBOL}: executable bytes differ from the modeled {isa} image")
    return code, branches


def call_targets(path, isa, begin, end, read, objdump):
    disasm = subprocess.check_output([objdump, "-d", f"--start-address={begin:#x}",
                                      f"--stop-address={end:#x}", str(path)], text=True)
    for row in disasm.splitlines():
        if isa == "x86_64" and re.search(r"\bcallq?\b", row):
            pc = int(row.split(":", 1)[0].strip(), 16)
            code = read(pc, 5)
            if code[0] == 0xE8:
                yield pc, pc + 5 + struct.unpack_from("<i", code, 1)[0], code
        elif isa == "arm64" and re.search(r"\bbl\b", row):
            pc = int(row.split(":", 1)[0].strip(), 16)
            code = read(pc, 4)
            word, = struct.unpack("<I", code)
            ac.require(word >> 26 == 0x25, f"{path}: unexpected direct call encoding")
            yield pc, pc + 4 * signed(word & 0x3FFFFFF, 26), code
        elif isa == "riscv64" and re.search(r"\bjalr\b", row):
            pc = int(row.split(":", 1)[0].strip(), 16) - 4
            if pc < begin:
                continue
            code = read(pc, 8)
            first, second = struct.unpack("<II", code)
            if first & 0xFFF == 0x97 and second & 0xFFFFF == 0x80E7:
                displacement, _, _ = relocation_disp(isa, "R_RISCV_CALL_PLT", code, 0)
                ac.require((pc + displacement) % 2 == 0, f"{path}: misaligned call target")
                yield pc, pc + displacement, code


def bind_product(path, target, preset, nm, objdump, required):
    os_name, isa = target.split("-", 1)
    symbols = symbol_addresses(path, nm)
    entries = symbols.get(SYMBOL, set())
    scopes = [
        scope for scope in ("lantern_bellatrix_", "lx_lantern_bellatrix_")
        if scope + CALLERS[0][0] in symbols
    ]
    if not scopes and not entries and not required:
        return None
    ac.require(scopes and (entries or os_name == "macos"),
               f"{path}: missing {SYMBOL} or its Bellatrix callers")
    data = path.read_bytes()
    mappings = list(executable_mappings(data, os_name, isa))

    def file_offset(address, size):
        offsets = [offset + address - start for start, length, offset in mappings
                   if start <= address and address + size <= start + length]
        ac.require(len(offsets) == 1, f"{path}: expected one RX range for {address:#x}+{size:#x}")
        return offsets[0]

    def read(address, size):
        return ac.chunk(data, file_offset(address, size), size)

    def one_symbol(name):
        addresses = symbols.get(name, set())
        ac.require(len(addresses) == 1, f"{path}: ambiguous or missing {name}")
        return next(iter(addresses))

    found = {}
    image, relocations = modeled_image(isa, os_name, preset)
    for scope in scopes:
        candidates = entries
        if not candidates:
            # Apple ld drops the object-local symbol. Find its complete body at the
            # direct destination immediately before the first Bellatrix caller.
            ac.require(not relocations, f"{path}: unresolved Mach-O leaf relocation")
            begin = one_symbol(scope + CALLERS[0][0])
            end = one_symbol(scope + CALLERS[0][1])
            candidates = {
                dest for _, dest, _ in call_targets(path, isa, begin, end, read, objdump)
                if len(image) <= begin - dest < len(image) + 16 and read(dest, len(image)) == image
            }
            ac.require(len(candidates) == 1, f"{path}: cannot identify {scope} leaf destination")
        for name, next_name, expected_count in CALLERS:
            begin, end = one_symbol(scope + name), one_symbol(scope + next_name)
            targets = tuple((site, dest, code) for site, dest, code in call_targets(path, isa, begin, end, read, objdump)
                            if dest in candidates)
            ac.require(len(targets) == expected_count,
                       f"{path}: expected {expected_count} transfers from {scope + name}; got {len(targets)}")
            for site, dest, code in targets:
                found.setdefault(dest, []).append(dict(caller=scope + name, site=site, target=dest,
                                                      instruction_bytes=code.hex()))
    if entries:
        ac.require(set(found) == entries, f"{path}: some Bellatrix leaf entries have no matching linked caller")
    bindings = []
    for entry, calls in sorted(found.items()):
        code, branches = linked_body(isa, os_name, preset, entry, read)
        if isa == "x86_64":
            ac.require(entry + len(code) <= 2**47, f"{path}: noncanonical low-half executable range")
        else:
            ac.require(entry % 4 == 0, f"{path}: unaligned code entry")
        record = dict(entry=entry, bytes=code.hex(), body_sha256=hashlib.sha256(code).hexdigest(),
                      file_offset=file_offset(entry, len(code)), caller_transfers=calls, branches=branches)
        if isa == "riscv64":
            bias = 0 if entry >= 0x80000000 else 0x80000000
            ac.require(0x80000000 <= entry + bias <= 0x100000000 - len(code),
                       f"{path}: relocated model entry exceeds Sail RAM")
            record.update(sail_bias=bias, sail_entry=entry + bias)
        bindings.append(record)
    return dict(binary=str(path), sha256=hashlib.sha256(data).hexdigest(),
                target=target, preset=preset, executable_mappings=mappings, bindings=bindings)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--directory", type=Path)
    parser.add_argument("--bodies", type=Path)
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--objdump", default="llvm-objdump")
    args = parser.parse_args()
    directory = args.directory or ac.ROOT / "build" / args.target
    bodies = {}
    for binary, preset, _ in profiles(directory, args.target):
        application = binary.name in {f"lantern-{preset}", f"lantern-{preset}.exe"}
        required = application or binary.name.startswith(f"runner-{preset}-bellatrix")
        record = bind_product(binary, args.target, preset, args.nm, args.objdump, required)
        if record:
            print(json.dumps(record))
            for binding in record["bindings"]:
                body = bytes.fromhex(binding["bytes"])
                ac.require(body == bodies.setdefault(preset, body),
                           f"{binary}: Bellatrix leaf differs from the other linked copies")
    if args.bodies:
        args.bodies.mkdir(parents=True, exist_ok=True)
        for preset, body in bodies.items():
            (args.bodies / f"all-zero-bellatrix-{preset}.bin").write_bytes(body)


if __name__ == "__main__":
    main()
