#!/usr/bin/env python3
"""Exercise every checked-size exit, exact and short allocations, and excess room."""
from pathlib import Path
import sys


def rows():
    limit = 1 << 64
    for slots in (0, 1, 2, 3, 7, 16, 24):
        for roots in (1, 2, 4, 8, 16, 32, 64):
            need = 64 + 104*slots + 8*roots
            for capacity in (8, 56, need-8, need-1, need, need+1, need+56, 4096):
                for first in (0, 1, limit-1, 0x123456789ABCDEF0):
                    yield slots, roots, first, capacity, int(capacity < need), need
    for slots, roots in ((0, 0), (1, 3), (8, 31), (0, 1 << 61), (1, 1 << 63),
                         (limit-1, 1), (limit//104+1, 1), (limit//104, 16),
                         ((limit-64)//104, 8), ((limit-9)//104, 1),
                         (0, 1 << 60), ((limit-73)//104, 1)):
        size = 64 + 104*slots + 8*roots
        bad = not roots or roots & (roots-1) or size >= limit
        for capacity in (8, 64, 4096):
            yield slots, roots, limit-1, capacity, 4 if bad else 1, 0 if bad else size


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for row in rows():
            print(*row, sep=",", file=out)
