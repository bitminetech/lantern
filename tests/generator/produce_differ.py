"""Equal keys and every one-bit change of 20-byte addresses and 32-byte roots."""
from pathlib import Path
import sys


def cases():
    for width in (20, 32):
        for seed, step in ((0, 0), (255, 0), (91, 73)):
            yield width, seed, step, 0, 0, 0, 0, 0
            yield width, seed, step, 0, 0, 1, 0, 0
            for bit in range(8 * width):
                yield width, seed, step, bit, 1 + bit % 2, 0, 0, 1


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for row in cases():
            print(*row, sep=",", file=out)
