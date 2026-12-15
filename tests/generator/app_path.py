"""Both sides of the path limit, with empty spans and byte offsets."""
import random
import sys


def cases():
    rng = random.Random(10102)
    for skip in (*range(8), 128, 289):
        for size in (0, 1, 8, 15, 1024, 4094, 4095, 4096, 4097):
            room = max(0, 4095-size)
            for length in (0, 1, 8, 31, max(0, room-1), room, room+1, 4096):
                yield skip, size, rng.randrange(8), length, rng.getrandbits(64)


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for row in cases():
            print(*row, sep=",", file=out)
