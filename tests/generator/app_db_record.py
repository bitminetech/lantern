"""Boundaries and malformed embedded ByteLists in mapped segment records."""
from pathlib import Path
import random
import sys


def cases():
    maximum = (1 << 64) - 1
    rng = random.Random(0xdb56)
    for _ in range(400):
        d = rng.randrange(64) * 8
        n = rng.randrange(64) * 8
        stop = d + 80 + n
        yield d, stop, n, n+24, 24
        yield d, stop+8, n, n+24, 24
        yield d, d+72, 0, 24, 24
        yield d, d+80, 0, 24, 24
        yield d, stop, n+1, n+25, 24
        yield d, stop, n, n+25, 24
        yield d, stop, n, n+24, rng.randrange(1 << 64)
        yield d, stop, maximum, 23, 24
        yield (1 << 44)-8, stop, 0, 24, 24
        yield d, 0, 0, 0, 0
        yield d, stop, rng.randrange(1 << 64), rng.randrange(1 << 64), 24


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", newline="\n") as out:
        for d, size, n, total, offset in cases():
            ok = d+80+n <= size and total == n+24 and offset == 24
            print(d, size, n, total, offset, d+56 if ok else 0, sep=",", file=out)
