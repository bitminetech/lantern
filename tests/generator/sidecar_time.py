"""Sidecar pruning at both sides of all checked clock boundaries."""
from pathlib import Path
import random
import sys

TOP = 2**64 - 1


def cases(k):
    for s in [0, 1, k-1, k, k+1, 2*k, TOP//12000, TOP//12000+1, TOP]:
        for duration in [1, 12000, TOP]:
            for genesis in [0, 1, TOP]:
                for epoch in [0, 1, TOP//k, TOP//k+1, TOP]:
                    start = min(TOP, s*duration+genesis)
                    for now, gap in [(max(0, start-1), 0), (start, 0), (max(0, start-1), 1), (TOP, 1)]:
                        yield s, duration, genesis, now, gap, epoch
    rng = random.Random(k)
    for i in range(512):
        yield tuple(rng.getrandbits(64 if (i >> j) & 1 else 18) for j in range(6))


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for k in (32, 8):
            for s, duration, genesis, now, gap, epoch in cases(k):
                future = min(TOP, now+gap) < min(TOP, s*duration+genesis)
                finalized = s <= epoch*k <= TOP
                print(s, duration, genesis, now, gap, epoch, k, 0, int(future or finalized), sep=",", file=out)
