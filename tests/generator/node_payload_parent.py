"""Payload parent fields with distinct bytes and u64 boundaries."""
import random
import sys


def cases():
    rng = random.Random(407798)
    yield [0] * 5
    yield [2**64 - 1] * 5
    yield list(range(5))
    for bit in range(64):
        yield [1 << ((bit + i) % 64) for i in range(5)]
    for _ in range(61):
        yield [rng.getrandbits(64) for _ in range(5)]


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for vector in cases():
            print(*vector, sep=",", file=out)
