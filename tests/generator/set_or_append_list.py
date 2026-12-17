"""Replacement, exact append and shortage cases with both boundary encodings."""
from pathlib import Path
import sys

with Path(sys.argv[1]).open("w", encoding="ascii") as out:
    for width in (1, 8, 40, 96, 128):
        for count in (0, 1, 3, 8):
            for pos in range(count + 1):
                for last in (0, 1):
                    for extra in (0, max(0, width-8), width):
                        capacity = (count*width + extra + 7) & ~7
                        fail = int(pos == count and (count+1)*width > capacity)
                        size = count + int(pos == count and not fail)
                        print(width, count, pos, last, capacity, fail, size, sep=",", file=out)
