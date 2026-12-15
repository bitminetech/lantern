"""Exercise path markers and the cases just before and after truncation."""
import random
import sys


def cases():
    rng = random.Random(291404)
    for used in (0, 1, 7, 8, 30, 255, 256, 504, 511, 512):
        space = 512 - used
        for skip in (24,):
            for length in (0, 1, 8, max(0, space - 1), space, space + 1, 512, 1025, 4095, 4096, 4097, 2**32, 2**63, 2**64-1, 513, 7):
                yield used, skip, length, rng.getrandbits(64)


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for row in cases():
            print(*row, sep=",", file=out)
