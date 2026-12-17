"""Slot boundaries, one-based check marker and maximum slots for both presets."""
from itertools import product
from pathlib import Path
import sys


def first(slot, length, slots):
    candidate = slot // slots + 1
    return candidate if length < candidate else 0


if __name__ == "__main__":
    limit = (1 << 64) - 1
    slots = (0, 1, 7, 8, 9, 31, 32, 33, 63, 64, 65, 127, 128, 129, 1 << 63, limit)
    parameters = (0, 1, 2, 3, 4, 5, 15, 16, 17, 4096, limit // 32, limit // 8, 1 << 63, limit)
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for args in product(slots + tuple(limit - i for i in range(128)), parameters):
            print(*args, first(*args, 32), first(*args, 8), 0, sep=",", file=out)
        for slot in slots + tuple(limit - i for i in range(128)):
            for width, delta in product((8, 32), (0, 1, 2)):
                marker = slot // width + delta
                print(slot, marker, first(slot, marker, 32), first(slot, marker, 8), 0, sep=",", file=out)
