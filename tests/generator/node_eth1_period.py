"""Vote-period boundaries, exact division, multiplication and addition overflow."""
from itertools import product
from pathlib import Path
import sys


def vote(slot, duration, genesis, period):
    ms = slot // period * period * duration + genesis
    return (ms // 1000, 0) if ms < 1 << 64 else (0, 4)


if __name__ == "__main__":
    limit = (1 << 64) - 1
    slots = (0, 1, 7, 31, 32, 33, 63, 64, 65, 2047, 2048, 2049, 4095, 4096, 1 << 63, limit)
    durations = (0, 1, 2, 31, 999, 1000, 12000, limit // 2048, limit // 32, 1 << 63, limit)
    origins = (0, 1, 31, 32, 999, 1000, 1001, 2047, 2048, limit - 2048, limit - 616, limit - 32, limit)
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for args in product(slots, durations, origins):
            print(*args, *vote(*args, 2048), *vote(*args, 32), sep=",", file=out)
