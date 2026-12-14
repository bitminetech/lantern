"""Enumerate every first-hole position, including the append position."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for count in range(48):
            for first in range(count + 1):
                rows = [104, 128, 384, 768][(first + count) % 4]
                spare = int(first == count or (first + count) % 2 == 0)
                stop = rows + 48 * (count + spare)
                print(rows, count, stop, first, count + int(first == count), sep=",", file=out)
