#!/usr/bin/env python3
"""Gloas pending builder withdrawals, including both failure statuses."""
import random
import sys


def rows():
    rng = random.Random(0x7810)
    high = (1 << 64) - 1
    for i in range(128):
        queued = (0, 1, 2, 3, 4, 14, 15, 16, 17, 33, 63)[i % 11]
        prior = (0, 1, 2, 3, 4, 13, 14, 15, 16)[(i // 5) % 9]
        first = (0, 1, high, high-1, high-14, high-15, rng.getrandbits(64))[i % 7]
        if i < 16:
            prior, queued = 0, 16
            first = high-i
        words = [rng.getrandbits(64) for _ in range(5)]
        words[4] = (0, (1 << 40)-1, 1 << 40, high, words[4])[i % 5]
        out = []
        for limit in (15, 3):
            count = min(queued, max(0, limit - prior))
            status = 13 if prior > limit else 4 if first+count > high else 0
            out.extend([status, count if status == 0 else 0])
        yield [queued, prior, first, *words, *out]


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii") as f:
        for row in rows():
            print(*row, file=f, sep=",")
