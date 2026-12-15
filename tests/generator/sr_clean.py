"""Individual capacities plus powers of two and their nearest neighbours."""
from pathlib import Path
import sys


def cases():
    yield from range(4097)
    for exponent in range(13, 16):
        for delta in (-1, 0, 1):
            yield (1 << exponent) + delta


def words(n):
    total = 0
    while n:
        total += (n + 63) // 64
        if n == 1:
            break
        n = (n + 1) // 2
    return total


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for n in cases():
            print(n, n % 255 + 1, words(n), 0, sep=",", file=out)
