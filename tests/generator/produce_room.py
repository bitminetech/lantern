"""Cover exact fits, short buffers, zero spans and 64-bit addition overflow."""
from itertools import product
from pathlib import Path
import sys


if __name__ == "__main__":
    edges = (0, 1, 23, 24, 25, 2**32, 2**63, 2**64-2, 2**64-1)
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for capacity, offset, count in product(edges, repeat=3):
            print(capacity, offset, count, int(offset + count > capacity), sep=",", file=out)
