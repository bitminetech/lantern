#!/usr/bin/env python3
"""Check empty gossip caches, all index rounding transitions, tail lengths and overflow paths."""
from pathlib import Path
import sys


def rows():
    lim = 1 << 64
    for k in (0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 60):
        for bits, blocks, roots in ((0, 0, 0), (1, 1, 1), (2, 0, 1)):
            for headers in range(8):
                slots = 1 << (2*k-1).bit_length() if k else 1
                need = 112 + ((4*slots + 7) & ~7) + 32*k + 320*bits + 48*blocks + 128*roots + headers
                assert need + 17 <= 4096
                for size in (8, 111, 112, need-1, need, need+17, 4096):
                    yield k, bits, blocks, headers, roots, size, int(size < need), need
    for n in range(6, 31):
        for k in ((1 << n)-1, 1 << n, (1 << n)+1):
            slots = 1 << (2*k-1).bit_length()
            need = 112 + 4*slots + 32*k
            yield k, 0, 0, 0, 0, 4096, int(need > 4096), need
    for k, b, c, h, r in (
            (1 << 31, 0, 0, 0, 0), (lim-1, 0, 0, 0, 0), (0, lim//320+1, 0, 0, 0),
            (5, lim//320, 0, 0, 0), (0, 0, lim//48+1, 0, 0), (0, 0, lim//48, 0, 0),
            (0, 0, 0, lim-120, 0), (0, 0, 0, 0, lim//128), (0, 0, 0, 8, lim//128-1),
            (1, 0, 0, 0, lim//128-1), (0, 0, 0, lim-121, 1)):
        yield k, b, c, h, r, 4096, 1, 0
    yield 0, 0, 0, lim-121, 0, 4096, 1, lim-1


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for row in rows():
            print(*row, sep=",", file=out)
