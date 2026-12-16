"""Newest Store, then oldest Seen, including a mismatch at every bit of the key."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for layout in range(4):
            for rows in range(7):
                for split in range(rows + 1):
                    for first in range(rows + 1):
                        result = first if first < rows else (1 << 64) - 1
                        bit = (rows * 17 + first + split * 31) % 256
                        print(layout, rows, split, first, bit, 0, result, sep=",", file=out)
            for bit in range(256):
                print(layout, 2, 1, 1, bit, 0, 1, sep=",", file=out)
