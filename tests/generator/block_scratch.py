"""Cross the sign bit and test every scratch phase as the largest one."""
import itertools
from pathlib import Path
import sys


def queries():
    top = (1 << 64) - 1
    half = 1 << 63
    sizes = (0, 192, half-1, half, top)
    counts = (0, 1, 32, (1 << 54), 1 << 56, (1 << 57)-1)
    narrow = (0, 112, (1 << 32)-1)
    for n, a, b, w, p, tx in itertools.product(counts, narrow, narrow, sizes, sizes, sizes):
        yield n, a, b, w, p, tx//2, tx-tx//2
    fixed = 1 << 20
    for fork, main in itertools.product(range(8), (False, True)):
        a = fixed + 240 + (0x530 if main else 0x170)
        b = fixed + 24 + (0x7210 if main else 0x910) if fork else 0
        w = fixed + (0xca8 if main else 0x3a8) if fork == 7 else 0
        p = fixed + (0x70c0 if main else 0x440) if fork == 7 else 0
        base = 0
        if 2 <= fork <= 6:
            base = fixed + 24 + (0x250 if fork == 2 else 0x270 if fork == 3 else 0x280)
            if fork >= 3:
                base += 0x318 if main else 0xd8
        for n, tx in ((0, 0), (512, 1), (1024, 65536), (1024, top-base)):
            yield n, a, b, w, p, tx if base else 0, base


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for row in queries():
            n, a, b, w, p, tx, base = row
            print(*row, max(a+80*n, b+8*n, w, p, tx+base), sep=",", file=out)
