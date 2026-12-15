"""Exercise the Gloas fork boundary, the three epochs and full-width slot arithmetic."""
from pathlib import Path
import sys


def queries(lg):
    mask = (1 << 64) - 1
    n = 1 << lg
    for state in (0, n-1, n, 2*n+1, 10000*n, (1 << 63)-1, 1 << 63, mask-n, mask):
        for delta in (-2, -1, 0, 1, 2):
            for lane in (0, 1, n//2, n-1):
                slot = ((state // n + delta) * n + lane) & mask
                epoch = slot // n
                for fork in (0, (epoch-1) & mask, epoch, epoch+1, (1 << 63)-1, 1 << 63, mask):
                    position = slot - (state // n)*n + n
                    valid = epoch >= fork and 0 <= position < 3*n
                    yield state, slot, fork, lg, position if valid else 0, 0 if valid else 71


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for lg in (3, 5):
            for row in queries(lg):
                print(*row, sep=",", file=out)
