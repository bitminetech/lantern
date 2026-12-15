"""Public follower fields, snapshot counts near both cutoffs and large byte totals."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for state in (0, 1, 2, 2**64 - 1):
            for blocks in (0, 1, 2**32, 2**57):
                for deposits in (0, 1, 15, 16, 17, 34, 2**32 - 1):
                    for first in (0, 1, 16, max(0, deposits - 17), max(0, deposits - 16),
                                  max(0, deposits - 15), deposits, deposits + 1, 2**64 - 1):
                        for leaves in (0, deposits, 2**32):
                            b, d, l, i = (blocks, min(16, max(0, deposits - first)), leaves, first)
                            if state != 1:
                                b, d, l, i = 0, 0, 0, 0
                            print(state, first, blocks, deposits, leaves, 24 + 88*b + 200*d + 32*l,
                                  b, d, l, i, sep=",", file=out)
