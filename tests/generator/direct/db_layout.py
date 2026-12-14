#!/usr/bin/env python3
"""Generate database part layout vectors from the field widths in docs/reference/db.md."""

import argparse
from pathlib import Path
import random

WORD = 1 << 64
FIXED = 64
SLOT_BYTES = 104
ROOT_BYTES = 8
CONCRETE_LIMIT = 65536


def expected(slots, roots, extent):
    root_offset = FIXED + slots * SLOT_BYTES
    required = root_offset + roots * ROOT_BYTES
    if not roots or roots & (roots - 1) or required >= WORD:
        return 4, 0, 0, 0
    if extent < required:
        return 1, 0, 0, required
    return 0, FIXED, root_offset, required


def vectors():
    cases = {(s, r, n) for s, r in ((0, 0), (0, 3), (12, 17), (WORD - 1, 1))
             for n in (8, 72, CONCRETE_LIMIT)}
    for exponent in range(64):
        roots = 1 << exponent
        max_slots = (WORD - 1 - FIXED - roots * ROOT_BYTES) // SLOT_BYTES
        for slots in {0, 1, max(0, max_slots - 1), max(0, max_slots), max(0, max_slots + 1)}:
            need = FIXED + slots * SLOT_BYTES + roots * ROOT_BYTES
            for extent in (8, CONCRETE_LIMIT, need - 1, need, need + 31, WORD - 1):
                if 8 <= extent < WORD:
                    cases.add((slots, roots, extent))
    for slots in (0, 1, 2, 5, 17, 257):
        for roots in (1, 2, 8, 64, 128):
            need = FIXED + slots * SLOT_BYTES + roots * ROOT_BYTES
            for extent in (8, 63, 64, need - 8, need - 1, need, need + 1, need + 8, need + 31):
                cases.add((slots, roots, extent))
    rng = random.Random(0xDB1A70)
    for _ in range(48):
        slots = rng.randrange(384)
        roots = 1 << rng.randrange(10)
        need = FIXED + slots * SLOT_BYTES + roots * ROOT_BYTES
        cases.add((slots, roots, need + rng.randrange(128)))
    for slots, roots, extent in sorted(cases):
        yield slots, roots, extent, *expected(slots, roots, extent)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_text("".join(",".join(map(str, row)) + "\n" for row in vectors()))


if __name__ == "__main__":
    main()
