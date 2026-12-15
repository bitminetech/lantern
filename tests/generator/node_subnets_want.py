"""Exercise each deadline independently, existing bits and unsigned boundaries."""
import random
import sys

WIDTH = 64
MAX = 2**64-1


def cases():
    for i in range(WIDTH):
        for seed in (0, MAX ^ (1 << i)):
            yield 3, seed, [4 if j == i else 3 for j in range(WIDTH)]
    rng = random.Random(17015)
    for i in range(256):
        time = (0, 1, MAX, MAX-1, 2**63-1, 2**63, rng.getrandbits(64))[i % 7]
        seed = (0, MAX, rng.getrandbits(64))[i % 3]
        yield time, seed, [rng.choice((time, max(0, time-1), min(MAX, time+1),
                                       rng.getrandbits(64))) for _ in range(WIDTH)]


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for now, mask, values in cases():
            result = mask
            for i, expiry in enumerate(values):
                if now < expiry:
                    result |= 1 << i
            print(now, mask, result, *values, sep=",", file=out)
