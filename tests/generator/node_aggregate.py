"""SSZ aggregate offsets, including unaligned messages and truncated fields."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for start in (24, 40, 128):
            for n in (0, 1, 3, 4, 11, 12, 13, 15, 16, 19, 23, 99, 100, 111, 112, 208, 216, 256, 512, 1024):
                for first in (0, 1, 2, 3, 4, 7, 8, 100, max(0, n-12), max(0, n-11), n, n+1, 2**32-1):
                    room = max(n-first, 0)
                    for inner in (0, 1, 8, 12, 108, max(0, room-1), room, room+1, 2**32-1):
                        ok = n >= 4 and first + 12 <= n and first + inner <= n
                        pos, length = (start + first + inner, room-inner) if ok else (0, 0)
                        print(start, n, first, inner, 0 if ok else 2**64-1, pos, length, sep=",", file=out)
