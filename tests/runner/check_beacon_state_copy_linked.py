#!/usr/bin/env python3
"""Match state copy bodies, linked descriptor tables and incoming calls."""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_beacon_state_copy_size_linked as sizing


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    return sizing.check_target(directory, target, nm, bodies, all_binaries, copying=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--target", required=True, choices=sizing.slot.TARGETS)
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--all-binaries", action="store_true")
    parser.add_argument("--write-bodies", action="store_true")
    args = parser.parse_args()
    for report in check_target(args.directory, args.target, args.nm, args.write_bodies, args.all_binaries):
        print(json.dumps(report, sort_keys=True))
