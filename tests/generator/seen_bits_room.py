#!/usr/bin/env python3
"""Generate independent SeenBits placement, padding and capacity tests."""

import argparse
from pathlib import Path
import random

STRIDE = 320
FIRST = 120  # Fixed header plus one padded index slot, with zero key capacity.
END = (1 << 64) - 8
MAX = (END - FIRST) // STRIDE


def cases():
    for capacity in (0, 1, 2, 65536, MAX - 1, MAX):
        for residue in range(0, STRIDE, 8):
            for count in sorted({0, capacity // 2, max(0, capacity - 1), capacity}):
                for high in (False, True):
                    yield capacity, count, residue, high
    for power in range(MAX.bit_length()):
        for capacity in ((1 << power) - 1, 1 << power, (1 << power) + 1):
            for count in sorted({0, capacity // 2, capacity}):
                for residue in (0, 8, 312):
                    yield capacity, count, residue, False
    rng = random.Random(0xB175)
    for _ in range(512):
        capacity = rng.randrange(MAX + 1)
        yield capacity, rng.randrange(capacity + 1), rng.randrange(40) * 8, rng.randrange(2)


def vectors():
    for capacity, used, padding, high in cases():
        length = capacity * STRIDE + padding
        if FIRST + length > END:
            continue
        end = END if high else FIRST + length
        bits = end - length
        free = (end - (bits + used * STRIDE)) // STRIDE
        yield end, bits - 8, bits, used, end, 0, free


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    with args.output.open("w") as stream:
        for row in vectors():
            stream.write(",".join(map(str, row)) + "\n")
