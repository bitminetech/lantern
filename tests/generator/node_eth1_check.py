#!/usr/bin/env python3
"""Create portable little-endian data vectors for the Node deposit follower check."""

import argparse
from pathlib import Path
import struct


def cases():
    # Electra validator.md polling note is an equality test. Fulu closes the
    # follower independently of the two counters, and older forks keep it open.
    maximum = (1 << 64) - 1
    pairs = ((0, 0), (1, 0), (0, 1), (0x100000000, 0),
             (0x1122334455667788, 0x1122334455667788),
             (0x1122334455667788, 0x1122334455667789),
             (0x1122334455667788, 0x1122334555667788),
             (1 << 63, 0), (maximum - 1, maximum), (maximum, maximum))
    for fork in range(8):
        for deposit, request in pairs:
            flag = (True, True, True, True, True, deposit != request, False, False)[fork]
            yield fork, deposit, request, flag


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_bytes(b"".join(struct.pack("<QQQQ", *case) for case in cases()))


if __name__ == "__main__":
    main()
