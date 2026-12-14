#!/usr/bin/env python3
"""Generate free SeenKey room vectors from the physical Seen part sizes."""

import argparse
from pathlib import Path
import random

FIXED = 112
KEY_STRIDE = 32
KEY_LIMIT = 1 << 31
U64_LIMIT = 1 << 64


def cases():
    sizes = {0, 1, 2, 3, 5, 65536, KEY_LIMIT - 1}
    for power in range(1, 31):
        boundary = 1 << power
        sizes.update((boundary - 1, boundary, boundary + 1))

    for capacity in sorted(sizes):
        for used in sorted({0, capacity // 2, max(0, capacity - 1), capacity}):
            for residue in range(0, KEY_STRIDE, 8):
                yield capacity, used, residue, 0
    for capacity in (0, 1, 65536, KEY_LIMIT - 1):
        for used in sorted({0, capacity}):
            for residue in range(0, KEY_STRIDE, 8):
                # Move the index and keys together so the end of the key
                # part is the highest representable aligned offset.
                yield capacity, used, residue, 1

    rng = random.Random(0x5EE4)
    for _ in range(256):
        capacity = rng.randrange(KEY_LIMIT)
        yield capacity, rng.randrange(capacity + 1), 8 * rng.randrange(4), 0


def vectors():
    for capacity, used, residue, high in cases():
        slots = 1 << (2 * capacity - 1).bit_length() if capacity else 1
        index_extent = (slots * 4 + 7) // 8 * 8
        part_extent = capacity * KEY_STRIDE + residue
        end = U64_LIMIT - 8 if high else FIXED + index_extent + part_extent
        start = end - part_extent
        index = start - index_extent
        free = (part_extent - used * KEY_STRIDE) // KEY_STRIDE
        yield end, index, start, used, end, 0, free


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    with args.output.open("w") as stream:
        for row in vectors():
            stream.write(",".join(map(str, row)) + "\n")


if __name__ == "__main__":
    main()
