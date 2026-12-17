#!/usr/bin/env python3
"""Thresholds, checked sums and capacities for both credential regimes."""
from pathlib import Path
import random
import sys

UNIT = 10**9
TOP = 2**64
DOWN = UNIT // 4
UP = 5 * DOWN


def expected(b, e, cap):
    if b + DOWN >= TOP or (b + DOWN >= e and e + UP >= TOP):
        return 4, e
    if b + DOWN < e or e + UP < b:
        return 0, min(b - b % UNIT, cap * UNIT)
    return 0, e


def cases():
    yield 0, 0, 0, 0, 0
    for e in (0, UNIT, 32*UNIT, 2048*UNIT, TOP-UP-1, TOP-UP, TOP-1):
        for b in (0, e-DOWN-1, e-DOWN, e-DOWN+1, e+UP-1, e+UP, e+UP+1,
                  TOP-DOWN-1, TOP-DOWN, TOP-1):
            if 0 <= b < TOP:
                for cred in (1, 2):
                    yield 3, 1, b, e, cred
    rng = random.Random(250000000)
    while True:
        n = rng.randrange(1, 17)
        yield n, rng.randrange(n), rng.randrange(3000*UNIT), rng.randrange(2049*UNIT), rng.choice((0, 1, 2, 255))


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii") as stream:
        for i, (n, j, b, e, cred) in zip(range(128), cases()):
            err, early = expected(b, e, 32)
            late = expected(b, e, 2048 if cred == 2 else 32)[1]
            print(n, j, b, e, cred, err, early, late, sep=",", file=stream)
