#!/usr/bin/env python3
"""Check the Gloas decision, argument addresses, calls, status branches and result loads."""
import argparse
from functools import cache
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
import check_node_store_slot_linked as slot
from check_get_seed_linked import function_image
from check_payload_vote_linked import DECISION_CALLERS, check_gloas

CALLERS = {"lantern_should_build_on_full": DECISION_CALLERS}


def wrapper(isa, preset, caller, which):
    node = caller == DECISION_CALLERS[0]
    if isa == "x86_64":
        args = "488dbc24e0000000488db42408010000"
        result = ("4885c07510" if node else "4885c00f85cf050000") + "488b842408010000"
    elif isa == "arm64":
        args = "e0830491e1230591"
        result = ("800000b5" if node else "802400b5" if preset == "mainnet" else "802300b5") + "e0a740f9"
    else:
        args = "8801ac11"
        result = ("09e5" if node else "63170550" if preset == "mainnet" else "63130550") + "2e75"
    return bytes.fromhex(args), bytes.fromhex(result)


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "gloas", name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    branches = [(8, 56), (20, 44)]
    expected = [(i, f".local+0x{to:x}", "R_RISCV_BRANCH") for i, to in branches]
    ac.require(relocs == expected, f"{name}: unexpected local transfers")
    data = bytearray(code)
    for i, to in branches:
        op, = struct.unpack_from("<I", code, i)
        ac.require(op & 0xfe000f80 == 0 and op & 0x7f == 0x63,
                   f"{name}: expected unrelocated B-type instruction at {i}")
        delta = to - i
        bits = (((delta >> 12) & 1) << 31 | ((delta >> 5) & 63) << 25 |
                ((delta >> 1) & 15) << 8 | ((delta >> 11) & 1) << 7)
        struct.pack_into("<I", data, i, op | bits)
    ac.check_riscv_instruction_boundaries(data)
    return bytes(data)


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    return check_gloas(directory, target, nm, bodies, all_binaries, CALLERS, image, wrapper, 1,
                       "should-build-on-full")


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
