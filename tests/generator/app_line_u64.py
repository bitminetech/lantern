"""Exercise every decimal width, every truncation length and u64 limits."""
import random
import sys


def cases():
    rng = random.Random(293056)
    for value in [0, 1, (1 << 64) - 1] + [10**i + d for i in range(1, 20) for d in (-1, 0, 1)]:
        for used in [0, 7, 255, *range(491, 513)]:
            yield used, value, len(str(value)), rng.getrandbits(64)


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for row in cases():
            print(*row, sep=",", file=out)
