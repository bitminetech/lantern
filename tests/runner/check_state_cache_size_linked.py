#!/usr/bin/env python3
"""Bind the size wrapper, its loaded constants and the complete nested layout call."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
import check_node_store_slot_linked as slot
from check_get_seed_linked import function_image
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader, readonly_mappings

from functools import cache
import struct

import check_sr_layout_linked as layout

NAME = "lantern_state_cache_size"
# The register-only prologue and epilogue have no relocations. The nested
# call has a fixed displacement in the same translation unit on each ISA.
SHAPE = {
    "x86_64": (272, 26, 10, 17, bytes.fromhex("dbfeffff")),
    "arm64": (240, 36, 12, 24, bytes.fromhex("beffff97")),
    "riscv64": (256, 30, 6, 16, bytes.fromhex("97000000e78000ef")),
}


@cache
def template(target, preset, fork):
    isa = target.split("-")[1]
    raw, relocs = function_image(target, preset, fork, NAME)
    _, length, field, call, operand = SHAPE[isa]
    ac.require(len(raw) == length, "unexpected wrapper size")
    expected = {
        "x86_64": [(field, "state_cache_trees", "rel32"), (call, layout.LEAF, "rel32")],
        "arm64": [(field, "state_cache_trees", "adrp"), (field+4, "state_cache_trees", "add_lo12"),
                  (call, layout.LEAF, "call")],
        "riscv64": [(field, "state_cache_trees", "R_RISCV_PCREL_HI20"),
                    (field+4, ".local+0x6", "R_RISCV_PCREL_LO12_I"),
                    (call, layout.LEAF, "R_RISCV_CALL_PLT")],
    }[isa]
    ac.require(relocs == expected, f"unexpected relocation list {relocs}")
    linked = bytearray(raw)
    linked[call:call+len(operand)] = operand
    return bytes(linked)


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    os_name, isa = target.split("-")
    distance, length, field, _, operand = SHAPE[isa]
    reports = layout.check_target(directory, target, nm, False, all_binaries)
    for report in reports:
        path = directory / report["binary"]
        raw = path.read_bytes()
        ac.require(hashlib.sha256(raw).hexdigest() == report["sha256"], "binary changed")
        read = mapped_reader(raw, tuple(executable_mappings(raw, os_name, isa)), path)
        ro = mapped_reader(raw, tuple(readonly_mappings(raw, os_name)), path)
        preset = report["preset"]
        blobs = {}
        for nested in report["bindings"]:
            fork, profile = nested["fork"], nested["profile"]
            site = nested["calls"][0]
            address, table = site["entry"], nested["table"]
            leaf = nested["address"]
            ac.require(address == leaf + distance and site["operand"] == operand.hex(), "wrong layout target")
            code = read(address, length)
            want = template(target, preset, fork)
            end = field + (4 if isa == "x86_64" else 8)
            ac.require(code[:field] == want[:field] and code[end:] == want[end:], "size code mismatch")
            # The wrapper proof decodes ADRP/ADD only. Reject relaxation even
            # though the generic layout checker also knows how to resolve ADR.
            if isa == "arm64":
                ac.require(code[field:field+4] != bytes.fromhex("1f2003d5"), "relaxed table reference")
            ac.require(layout.address(isa, read, address + field - (3 if isa == "x86_64" else 0)) == table,
                       "wrong constant operand")
            if isa == "riscv64":
                # Sail fetches a 32-bit word for the aligned halfword at +28.
                read(address, 32)
                ac.require(address+nested["bias"]+32 <= 2**32, "fetch outside Sail RAM")
            nested.update(name=NAME, address=address, layout_address=leaf, calls=[site],
                          layout_sha256=nested["body_sha256"], body_sha256=hashlib.sha256(code).hexdigest(),
                          table_operand=code[field:end].hex())
            if bodies and path.name.startswith("lantern-"):
                child = layout.image(target, preset, fork)
                size = len(layout.descriptors(preset, fork == "gloas"))
                blob = blobs.setdefault(profile, bytearray())
                blob += struct.pack("<5Q", leaf, address, table, len(child), size)
                blob += child + code + ro(table, size)
        for profile, blob in blobs.items():
            (directory / f"state-cache-size-{preset}-{profile}.bin").write_bytes(blob)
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
