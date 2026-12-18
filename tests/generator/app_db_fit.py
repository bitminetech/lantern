"""Both growth decisions, including exact powers of two and slot counts above 2^63."""
from itertools import product
from pathlib import Path
import sys


if __name__ == "__main__":
    values = [0, 1, 2, (1 << 64) - 1] + [(1 << k) + d for k in (3, 5, 16, 32, 48, 62, 63) for d in (-1, 0, 1)]
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for roots, slots, need in product(values, repeat=3):
            result = 1 if slots < need else 2 * int(roots <= slots * 2)
            print(roots, slots, need, (roots ^ slots ^ need) & 255, result, sep=",", file=out)
