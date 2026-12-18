#!/usr/bin/env python3
"""Bind the initializer, its descriptor table and both nested layout calls."""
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

NAME = "lantern_state_cache_init"
# Distance from the local helper, body size, and (table, call, operand)
# for each of the sizing and initialization passes.
SHAPE = {
    "x86_64": (304, 102, [(16, 28, "b0feffff"), (73, 83, "79feffff")]),
    "arm64": (288, 104, [(12, 28, "b1ffff97"), (68, 80, "a4ffff97")]),
    "riscv64": (288, 90, [(8, 20, "97000000e780c0ec"), (58, 68, "97000000e780c0e9")]),
}


@cache
def template(target, preset, fork):
    isa = target.split("-")[1]
    raw, relocs = function_image(target, preset, fork, NAME)
    _, length, sites = SHAPE[isa]
    ac.require(len(raw) == length, "unexpected wrapper size")
    expected = []
    linked = bytearray(raw)
    for field, call, value in sites:
        expected += {
            "x86_64": [(field, "state_cache_trees", "rel32"), (call, layout.LEAF, "rel32")],
            "arm64": [(field, "state_cache_trees", "adrp"), (field+4, "state_cache_trees", "add_lo12"),
                      (call, layout.LEAF, "call")],
            "riscv64": [(field, "state_cache_trees", "R_RISCV_PCREL_HI20"),
                        (field+4, f".local+{field:#x}", "R_RISCV_PCREL_LO12_I"),
                        (call, layout.LEAF, "R_RISCV_CALL_PLT")],
        }[isa]
        operand = bytes.fromhex(value)
        linked[call:call+len(operand)] = operand
    if isa == "riscv64":
        expected.insert(3, (38, ".local+0x52", "R_RISCV_BRANCH"))
        layout.patch_local(linked, 38, "R_RISCV_BRANCH", 0x52)
    ac.require(relocs == expected, f"unexpected relocation list {relocs}")
    return bytes(linked)


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    os_name, isa = target.split("-")
    distance, length, sites = SHAPE[isa]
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
            calls = nested["calls"][1:]
            address, table = calls[0]["entry"], nested["table"]
            leaf = nested["address"]
            ac.require(address == leaf + distance and len(calls) == 2, "wrong layout location")
            code = read(address, length)
            want = bytearray(template(target, preset, fork))
            operands = []
            for site, (field, _, operand) in zip(calls, sites):
                ac.require(site["entry"] == address and site["operand"] == operand, "wrong layout call")
                end = field + (4 if isa == "x86_64" else 8)
                if isa == "arm64":
                    ac.require(code[field:field+4] != bytes.fromhex("1f2003d5"), "relaxed table reference")
                at = address + field - (3 if isa == "x86_64" else 0)
                ac.require(layout.address(isa, read, at) == table, "wrong constant operand")
                want[field:end] = code[field:end]
                operands.append(code[field:end].hex())
            ac.require(code == want, "initializer code mismatch")
            if isa == "riscv64":
                read(address, 92)
                ac.require(address+nested["bias"]+92 <= 2**32, "fetch outside Sail RAM")
            nested.update(name=NAME, address=address, layout_address=leaf, calls=calls,
                          layout_sha256=nested["body_sha256"], body_sha256=hashlib.sha256(code).hexdigest(),
                          table_operands=operands)
            if bodies and path.name.startswith("lantern-"):
                child = layout.image(target, preset, fork)
                size = len(layout.descriptors(preset, fork == "gloas"))
                blob = blobs.setdefault(profile, bytearray())
                blob += struct.pack("<5Q", leaf, address, table, len(child), size)
                blob += child + code + ro(table, size)
        for profile, blob in blobs.items():
            (directory / f"state-cache-init-{preset}-{profile}.bin").write_bytes(blob)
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
