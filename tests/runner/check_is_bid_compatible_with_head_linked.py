#!/usr/bin/env python3
"""Check the Gloas decision, argument addresses, calls, status branches and result loads."""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_node_store_slot_linked as slot
from check_payload_vote_linked import check_gloas, image

CALLERS = {"lantern_is_bid_compatible_with_head": ("lantern_validate_execution_payload_bid_gossip",)}


def wrapper(isa, preset, caller, which):
    if isa == "x86_64":
        args = "488dbc2448010000488db42488010000"
        result = "4885c00f855e0500004883bc2488010000000f8443050000"
    elif isa == "arm64":
        args = "e0230691e1230791"
        result = "002200b5e9e740f9692100b4" if preset == "mainnet" else "002100b5e9e740f9692000b4"
    else:
        args = "2812ac12"
        result = "631f054ab6726387024a" if preset == "mainnet" else "631b054ab6726383024a"
    return bytes.fromhex(args), bytes.fromhex(result)


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    return check_gloas(directory, target, nm, bodies, all_binaries, CALLERS, image, wrapper, 1,
                       "is-bid-compatible-with-head")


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
