#!/usr/bin/env python3
"""Check the Gloas decision, argument addresses, calls, status branches and result loads."""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_node_store_slot_linked as slot
from check_payload_vote_linked import check_gloas, image

CALLERS = {"lantern_should_extend_payload": ("lantern_head",)}


def wrapper(isa, preset, caller, which):
    if isa == "x86_64":
        args = "488dbc24e0000000488db42408010000"
        result = "4885c00f85a6010000488b942408010000"
    elif isa == "arm64":
        args = "e0830491e1230591"
        result = "400c00b5e1a740f9"
    else:
        args = "8801ac11"
        result = "63130510ae75"
    return bytes.fromhex(args), bytes.fromhex(result)


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    return check_gloas(directory, target, nm, bodies, all_binaries, CALLERS, image, wrapper, 1,
                       "should-extend-payload")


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
