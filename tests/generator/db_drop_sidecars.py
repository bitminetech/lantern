"""Aligned cutoffs around both ends of the live Db range."""
import random
import sys


def cases():
    rng = random.Random(492038)
    for cutoff in (0, 8192, 2**32, 2**63, 2**64 - 8192):
        for length in (0, 1, 2, 3, 8, 16, 31, 64):
            for delta in (-8192, -length-1, -length, -length+1, -1, 0, 1, 7777):
                first = max(0, min(cutoff + delta, 2**64 - 1 - length))
                yield first, first + length, cutoff, rng.getrandbits(64)


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for vector in cases():
            print(*vector, sep=",", file=out)
