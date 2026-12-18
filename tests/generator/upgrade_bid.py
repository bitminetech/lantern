#!/usr/bin/env python3
"""Fulu header projections and the 31 output words of a Gloas self-build bid."""
import random
import sys


def rows():
    rng = random.Random(0x7732)
    mask = (1 << 64) - 1
    root = [0xd438e6c309ab687, 0xce275eacc4f75708, 0x5d2e3cd40811facf, 0x23a4a7fe568038f7]
    for i in range(128):
        values = [rng.getrandbits(64) for _ in range(18)]
        if i < 2:
            values = [mask * i] * 18
        elif i < 66:
            values = [(1 << ((i + j - 2) % 64)) for j in range(18)]
        elif i < 84:
            values = [mask if j == i - 66 else 0 for j in range(18)]
        bid = [248, *values[:16], 0, 0, 0, values[16], mask, values[17], 0, 0, 248, 0, *root]
        yield [*values, *bid]


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii") as f:
        for row in rows():
            print(*row, file=f, sep=",")
