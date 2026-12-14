#!/usr/bin/env python3
"""Generate DbRoom sizing vectors from the layout in docs/reference/db.md."""

import argparse
from pathlib import Path
import random

LIMIT = 1 << 64
SLOT_STRIDE = 104
ROOT_STRIDE = 8
HEADER = 64


def expected(slots, roots):
    total = HEADER + slots * SLOT_STRIDE + roots * ROOT_STRIDE
    if roots == 0 or roots.bit_count() != 1 or total >= LIMIT:
        return 4, 0
    return 0, total


def vectors():
    cases = {(0, 0), (0, 1), (0, 3), (2, 4), (LIMIT - 1, (1 << 63) + 1)}
    slot_max = (LIMIT - 1) // SLOT_STRIDE
    for exponent in range(64):
        roots = 1 << exponent
        for candidate in {0, 1, roots, roots - 1, roots + 1}:
            for slots in {0, 1, slot_max, slot_max + 1, LIMIT - 1}:
                cases.add((slots, candidate))
        # Test both sides of the total and parts-only boundaries independently.
        for limit in (LIMIT - 1 - HEADER, LIMIT - 1):
            threshold = (limit - roots * ROOT_STRIDE) // SLOT_STRIDE
            for slots in (threshold - 1, threshold, threshold + 1):
                if slots >= 0:
                    cases.add((slots, roots))
    rng = random.Random(0xDB51AE)
    for _ in range(256):
        cases.add((rng.getrandbits(64), rng.getrandbits(64)))
    for slots, roots in sorted(cases):
        yield slots, roots, *expected(slots, roots)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_text("".join(",".join(map(str, case)) + "\n" for case in vectors()))


if __name__ == "__main__":
    main()
