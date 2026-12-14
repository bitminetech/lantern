#!/usr/bin/env python3
"""Independent Phase 0 portable sizing vectors, using unbounded integers."""

import argparse
import csv
from pathlib import Path
import random

U64 = (1 << 64) - 1
VOTES, ROOTS, ATTESTATIONS = 1, 6, 7
STRIDES = {0: 136, VOTES: 72, ROOTS: 32, ATTESTATIONS: 848}
# Fixed-field component sum excluding the preset vectors.
VECTORS = {"mainnet": (8192, 65536, 8192), "minimal": (64, 64, 64)}


def fixed_size(preset):
    historical_slots, historical_epochs, slashing_epochs = VECTORS[preset]
    return 488 + 64 * historical_slots + 32 * historical_epochs + 8 * slashing_epochs


def expected(preset, deposits, room):
    counts_and_strides = (
        (room[ROOTS], 32), (room[VOTES], 72), (deposits + room[0], 128),
        (deposits + room[0], 8), (room[ATTESTATIONS], 424), (room[ATTESTATIONS], 424),
    )
    size = fixed_size(preset) + sum((count * stride + 7) // 8 * 8
                                    for count, stride in counts_and_strides)
    return (0, size) if size <= U64 else (4, 0)


def cases(preset):
    fixed = fixed_size(preset)
    zero = (0,) * 10
    yield 0, zero
    yield 0, tuple(range(1, 11))
    yield U64, (1,) + zero[1:]
    yield U64, zero
    for ignored in sorted(set(range(10)) - STRIDES.keys()):
        room = list(zero)
        room[ignored] = U64
        yield 0, tuple(room)
    for index, stride in STRIDES.items():
        room = list(zero)
        for limit in ((U64 - fixed) // stride, U64 // stride):
            for count in range(limit - 2, limit + 3):
                room[index] = count
                yield 0, tuple(room)
                if index == 0:
                    yield count, zero
                    room[index] = count // 2
                    yield count - room[index], tuple(room)
                    yield room[index], tuple(room)  # legal read-only buffer overlap
    # The exact largest representable eight-byte-aligned value and its successor.
    room = list(zero)
    target = U64 & ~7
    room[VOTES] = ((target - fixed) // 8) % 4
    room[ROOTS] = (target - fixed - room[VOTES] * 72) // 32
    for change in range(-2, 3):
        nearby = room.copy()
        nearby[ROOTS] += change
        yield 0, tuple(nearby)

    rng = random.Random(603264)
    for width in (1, 8, 32, 53, 54, 55, 56, 57, 58, 60, 63, 64):
        for _ in range(32):
            values = [rng.getrandbits(width) if i in STRIDES else rng.getrandbits(64)
                      for i in range(10)]
            yield rng.getrandbits(width), tuple(values)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("preset", choices=VECTORS)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    with args.out.open("w", newline="") as file:
        writer = csv.writer(file, lineterminator="\n")
        for deposits, room in sorted(set(cases(args.preset))):
            writer.writerow((deposits, *room, *expected(args.preset, deposits, room)))


if __name__ == "__main__":
    main()
