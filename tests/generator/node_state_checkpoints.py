"""Three checkpoints with distinct roots and epoch boundaries."""
import random
import sys


def cases():
    rng = random.Random(407798)
    yield [0] * 15
    yield [2**64 - 1] * 15
    yield list(range(15))
    for bit in range(64):
        yield [1 << ((bit + i) % 64) for i in range(15)]
    for _ in range(61):
        yield [rng.getrandbits(64) for _ in range(15)]


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for vector in cases():
            print(*vector, sep=",", file=out)
