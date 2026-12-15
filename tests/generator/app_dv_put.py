"""Event queue appends at exact fit, short capacity and unaligned source offsets."""
import random
import sys


def cases():
    rng = random.Random(359012)
    for cap in (0, 8, 24, 56, 512, 4096):
        for used in (0, min(1, cap), cap//2, max(0, cap-1), cap):
            for skip in range(8):
                for length in (0, 1, 56, max(0, cap-used-1), cap-used, cap-used+1):
                    yield cap, used, skip, length, rng.getrandbits(64)


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for row in cases():
            print(*row, sep=",", file=out)
