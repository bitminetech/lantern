"""Gloas state availability, duplicate Store roots, and all single-bit misses."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for preset in range(2):
            for held in range(2):
                for count in range(7):
                    for first in range(count+1):
                        result = first if not held and first < count else (1 << 64) - 1
                        print(preset, count, held, first, (count*17+first)%256, 0, result, sep=",", file=out)
                for bit in range(256):
                    print(preset, 2, held, 1, bit, 0, (1 << 64) - 1 if held else 1, sep=",", file=out)
