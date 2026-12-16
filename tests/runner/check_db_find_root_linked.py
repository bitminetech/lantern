#!/usr/bin/env python3
"""Bind the root-to-slot wrapper and its verified lookup to linked callers and both core profiles."""
import argparse
import hashlib
import json
from pathlib import Path
import sys
import struct

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_sha256_at_linked import patch_local
import check_node_store_slot_linked as slot
from check_get_seed_linked import function_image, profiles, signed_call
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses

from check_db_find_linked import image as lookup_image

ROOT = "lantern_db_find_root"
LOOKUP = "lantern_db_find"
CALLERS = {
    "lantern_node_archive": 1,
    "lantern_node_request": 5,
    "lantern_node_api_db_ref": 1,
    "lantern_node_api_block": 1,
    "lantern_node_api_envelope": 1,
    "lantern_node_headers_next": 1,
}


def linked_wrapper(target, preset, isa, read, entry, lookup):
    raw, relocs = function_image(target, preset, None, ROOT)
    code = bytearray(raw)
    off, kind = {"x86_64": (14, "rel32"), "arm64": (16, "call"),
                 "riscv64": (8, "R_RISCV_CALL_PLT")}[isa]
    expected = [(off, LOOKUP, kind)]
    if isa == "riscv64":
        expected.append((24, ".local+0x24", "R_RISCV_BRANCH"))
        patch_local(code, 24, "R_RISCV_BRANCH", 36)
    ac.require(relocs == expected, f"{ROOT}: unexpected relocations {relocs}")
    dest, disp, operand = signed_call(isa, read, entry, off)
    ac.require(dest == lookup, f"{ROOT}: call does not reach the verified lookup")
    if isa == "riscv64":
        ac.require((entry + off + disp) % 2 == 0, "odd JALR address")
    code[off:off + len(operand)] = operand
    if isa == "riscv64":
        ac.check_riscv_instruction_boundaries(code)
    ac.require(read(entry, len(code)) == code, f"{ROOT}: linked bytes differ")
    return bytes(code)


def caller_offsets(obj, caller, os_name, isa):
    if (os_name, isa) == ("macos", "arm64"):
        symbol = obj.functions[caller]
        raw = ac.chunk(obj.text, symbol.offset, symbol.size)
        return slot.decoded_calls(isa, raw, symbol.offset, obj.functions[ROOT].offset)
    return [offset - int(isa == "x86_64")
            for offset, name, _ in ac.normalize_slice(obj, caller).relocations
            if name.removeprefix("_").removeprefix("lx_") == ROOT]


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    os_name, isa = target.split("-")
    reports = []
    for path, preset, accelerated in profiles(directory, target):
        app = path.name.startswith("lantern-")
        if not app and not all_binaries:
            continue
        raw = path.read_bytes()
        mappings = tuple(executable_mappings(raw, os_name, isa))
        read = mapped_reader(raw, mappings, path)
        syms = symbol_addresses(path, nm)

        def named(name):
            choices = syms.get(name, ())
            ac.require(len(choices) == 1, f"{path}: expected one {name}")
            return next(iter(choices))

        entries = []
        for prefix in (("", "lx_") if app and isa != "riscv64" else ("",)):
            obj = archive_object(directory, preset, prefix, "common", os_name, isa)
            anchor = prefix + slot.ANCHOR
            base = named(anchor) - obj.text_labels[anchor]

            def entry(name):
                if isa == "riscv64":
                    return named(name)
                return base + obj.functions[name].offset

            root = named(prefix + ROOT)
            lookup = entry(LOOKUP)
            canonical = archive_object(directory, preset, "", "common", os_name, isa)
            if isa != "riscv64":
                ac.require(root - lookup == canonical.functions[ROOT].offset - canonical.functions[LOOKUP].offset,
                           f"{path}: wrong wrapper location")
            code = linked_wrapper(target, preset, isa, read, root, lookup)
            helper = lookup_image(target, preset, LOOKUP)
            ac.require(read(lookup, len(helper)) == helper, f"{path}: lookup bytes differ")
            ac.require(lookup + len(helper) <= root, f"{path}: invalid lookup placement")
            calls = []
            for caller, count in CALLERS.items():
                sym = obj.functions[caller]
                start = entry(caller)
                actual = slot.decoded_calls(isa, read(start, sym.size), start, root)
                expected = caller_offsets(canonical, caller, os_name, isa)
                ac.require(len(expected) == count and actual == expected,
                           f"{path}: {caller} calls at {actual}, expected {count} at {expected}")
                for off in actual:
                    pc = start + off
                    dest, disp, operand = signed_call(isa, read, pc, int(isa == "x86_64"))
                    ac.require(dest == root and (isa != "riscv64" or (pc + disp) % 2 == 0),
                               f"{path}: wrong {caller} destination")
                    calls.append(dict(caller=caller, site=pc, entry=start, resume=pc + slot.CALL_BYTES[isa],
                                      displacement=disp, operand=operand.hex()))
            profile = "lx" if prefix or accelerated else "scalar"
            bias = 0
            if isa == "riscv64":
                bias = 0 if lookup >= 0x80000000 else 0x80000000
                ac.require((root | lookup) % 4 == 0 and 0x80000000 <= lookup + bias
                           and root + bias + len(code) + 2 <= 0x100000000, "invalid Sail RAM mapping")
            elif isa == "arm64":
                ac.require((root | lookup) % 4 == 0, "unaligned instructions")
            else:
                ac.require(0 < lookup < root < 2**47 - len(code), "noncanonical address")
            if bodies and app:
                # Preserve the linked relative displacement without executing unrelated bytes.
                offset = root - lookup
                ac.require(offset + len(code) < 16384, "linked pair exceeds runner mapping")
                pair = struct.pack("<Q", offset) + helper + bytes(offset - len(helper)) + code
                (directory / f"db-find-root-{preset}-{profile}.bin").write_bytes(pair)
            entries.append(dict(name=ROOT, profile=profile, address=root, bias=bias, calls=calls,
                                body_sha256=hashlib.sha256(code).hexdigest(), lookup=lookup,
                                lookup_sha256=hashlib.sha256(helper).hexdigest()))
        exported = syms[ROOT] | syms.get("lx_" + ROOT, set())
        ac.require({x["address"] for x in entries} == exported, f"{path}: unbound {ROOT}")
        reports.append(dict(binary=path.name, sha256=hashlib.sha256(raw).hexdigest(), target=target,
                            preset=preset, bindings=entries))
    ac.require(reports, f"no linked products for {target}")
    return reports


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--target", required=True, choices=slot.TARGETS)
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--all-binaries", action="store_true")
    parser.add_argument("--write-bodies", action="store_true")
    args = parser.parse_args()
    for report in check_target(args.directory, args.target, args.nm, args.write_bodies, args.all_binaries):
        print(json.dumps(report, sort_keys=True))
