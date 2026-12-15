"""Every admitted pair of lengths, both with independent and repeated inputs."""
import random
import sys


def cases():
    rng = random.Random(193192)
    for n in range(17):
        for m in range(17 - n):
            yield n, m, rng.getrandbits(64), 0
    for n in range(9):
        yield n, n, rng.getrandbits(64), 1


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for vector in cases():
            print(*vector, sep=",", file=out)
