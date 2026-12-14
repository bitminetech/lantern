"""Mix P2P and other node events with varying envelope and payload extents."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for count in range(16):
            for mask in [0, 65535, 0xaaaa, 0x5555, 1, 0x8000, 0x21a4, 0x6db6]:
                for taken in [0, 1, 2, 3, 4, 7, 8, count, 1 << 63, (1 << 64) - 1]:
                    pos, skip, first, total = 0, taken, None, 0
                    for j in range(count):
                        size = 16 + 8 * ((j + count) % 7)
                        if mask & (1 << j):
                            if skip:
                                skip -= 1
                            else:
                                if first is None:
                                    first = pos
                                total += size
                            pos += size
                        pos += 16 + 8 * (j % 3)
                    print(count, mask, taken, pos, pos if first is None else first, total,
                          sep=",", file=out)
