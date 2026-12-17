"""Whole node ranges, with and without sufficient queue space."""
from pathlib import Path
import sys


def rows():
    for count in range(16):
        for mask in (0, 65535, 0xaaaa, 0x5555, 1, 0x8000, 0x21a4, 0x6db6):
            size = 0
            added = 0
            for j in range(count):
                inner = 16 + 8 * ((j + count) % 7) if mask & (1 << j) else 0
                size += 16 + 8 * (j % 3) + inner
                added += inner
            for used in (0, 16, 136):
                for free in (0, max(0, added - 8), added, added + 8, 2048):
                    yield count, mask, size, added, used, free


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for row in rows():
            print(*row, sep=",", file=out)
