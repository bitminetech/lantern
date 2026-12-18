"""Builder liveness at both saturation points and each policy threshold."""
from itertools import product
from pathlib import Path
import sys


if __name__ == "__main__":
    limit = (1 << 64) - 1
    values = (0, 1, 3, 4, 5, 1 << 63, limit - 4, limit)
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for slot, head, epoch, finalized, skips in product(
                values, values, values, values, (0, 1, 7, 8, 9, 32, 1 << 63, limit)):
            ok = slot <= head + 4 and epoch <= finalized + 3 and skips <= 8
            print(slot, head, epoch, finalized, skips, (slot ^ head ^ skips) & 255, int(ok),
                  sep=",", file=out)
