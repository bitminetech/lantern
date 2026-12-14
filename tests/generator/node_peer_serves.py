"""Cover both status states, epoch boundaries and unsigned overflow."""
from itertools import product
from pathlib import Path
import sys


if __name__ == "__main__":
    top = (1 << 64) - 1
    flags = (0, 1, 4, 5, top - 1, top)
    heads = (0, 1, top - 32, top - 31, top - 8, top - 7, top - 1, top)
    starts = (0, 1, 9, top - 1, top)
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for bits, head, first in product(flags, heads, starts):
            for slot in (0, first, (first - 1) & top, head, (head + 8) & top,
                         (head + 9) & top, (head + 32) & top, (head + 33) & top, top):
                values = [int(bits & 1 and first <= slot <= head + n) for n in (32, 8)]
                print(bits, head, first, slot, *values, sep=",", file=out)
