"""Withdrawal queue length, processed count and initial byte seed."""
import random
import sys


def cases():
    rng = random.Random(718883)
    for count in (0, 1, 2, 3, 7, 8, 16, 31, 32, 63, 64, 65, 127, 128, 255, 256):
        for drop in (0, 1, count // 2, max(0, count - 1), count, count + 1,
                     2**64 - 1, rng.randrange(0, count + 2)):
            yield count, drop, rng.getrandbits(64)


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for vector in cases():
            print(*vector, sep=",", file=out)
