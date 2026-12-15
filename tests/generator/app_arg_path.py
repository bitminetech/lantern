"""Checkpoint arguments at unaligned offsets and on both sides of the path limit."""
import random
import sys


def cases():
    rng = random.Random(291405)
    for used in (0, 7, 4096, 2**64-1):
        for skip in (*range(8), 40, 247, 4095, 4096):
            for length in (0, 1, 7, 8, 16, 63, 512, 4095, 4096, 4097, 8192, 2**64-1):
                yield used, skip, length, rng.getrandbits(64)


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for row in cases():
            print(*row, sep=",", file=out)
