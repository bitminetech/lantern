"""Signed bid boundaries, missing fields, empty sections and large offsets."""
import itertools
from pathlib import Path
import sys


def queries():
    for start, h in ((100, 84), (100, 88), (100, 92), (0, 0), (1, 4)):
        for a, b, c in itertools.product((0, 1, 4, 48, 512, 2**16, 2**30), repeat=3):
            for high in (False, True):
                n = start+h+a+b+c
                s = start if not high else (1 << 64)-1-(n-start)
                yield s, h, h+a, h+a+b, s+h+a+b+c, s, s+h, a, s+h+a, b, s+h+a+b, c


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for row in queries():
            print(*row, sep=",", file=out)
