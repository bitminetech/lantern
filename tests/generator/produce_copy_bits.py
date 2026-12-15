"""Public packed bitlists at every bit alignment, including partial final bytes."""
import random
import sys


def cases():
    rng = random.Random(985164)
    for start in range(64):
        for size in (0, 1, 7, 8, 9, 128, 2047, 2048):
            row = [rng.randrange(256) for _ in range(4)]
            if start % 4 == 0:
                row[:2] = [255 if start % 8 else 0, 0]
            if start % 5 == 1:
                row[2:] = [255 if start % 10 == 1 else 0, 0]
            yield start, size, *row
    for end in (8248, 131128):
        yield end - 2048, 2048, 0x5a, 17, 0xa5, 119
        yield end - 1, 1, 255, 0, 0, 0


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for pos, size, src, step, fill, inc in cases():
            print(pos, size, src, step, fill, inc, 0, pos + size, sep=",", file=out)
