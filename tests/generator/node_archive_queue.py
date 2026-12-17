"""Archive segment changes, offset zero, full and delta state records, root bits."""
from itertools import product
from pathlib import Path
import sys


if __name__ == "__main__":
    end = (1 << 64) - 1
    slots = (0, 1, 8191, 8192, 8193, 1 << 32, 1 << 63, end)
    ids = (0, 1, 255, 1 << 32, 1 << 63, end)
    offsets = (0, 1, 8, 80, 1 << 32, (1 << 44) - 8, 1 << 63, end)
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for i, (slot, state, off, delta, fill) in enumerate(product(slots, ids, offsets, (0, 1, end, 1 << 63), (0, 167, 255))):
            seg = slot // 8192
            previous = (seg + delta) & end
            start = off if previous == seg else 0
            root = [((i + 19*j) * 0x9e3779b97f4a7c15) & end for j in range(4)]
            root[(i // 64) % 4] ^= 1 << (i % 64)
            print(slot, state, previous, off, *root, fill,
                  state, seg, start, 5 if start else 4, slot, 0, *root, 0, 0, 0, sep=",", file=out)
