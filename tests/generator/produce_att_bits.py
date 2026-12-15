"""Exercise each data bit and every subset of up to eight matching aggregates."""
from pathlib import Path
import sys


def cases():
    for bit in range(1024):
        yield 3, 5, bit, bit % 256, 2047, 1
    for n in range(9):
        for mask in range(1 << n):
            for base, step in ((0, 0), (2048, 0), (1, 237)):
                yield n, mask, (mask * 7) % 1024, 165, base, step


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for n, mask, bit, fill, base, step in cases():
            total = sum((base + j * step) % 2049 for j in range(n) if mask >> j & 1)
            print(n, mask, bit, fill, base, step, 0, total, sep=",", file=out)
