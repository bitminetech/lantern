"""Cross malformed-list markers, real counts and full-width raw inputs."""
from pathlib import Path
import sys


def count(n):
    return 0 if n == 2**64 - 1 else n


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        values = (*range(32), *(2**n + d for n in (16, 30, 32, 63) for d in (-1, 0, 1)),
                  2**64 - 4, 2**64 - 3, 2**64 - 2, 2**64 - 1)
        for x in values:
            for y in values:
                for poison in (0, 0xa7, 255):
                    print(x, y, poison, count(x), count(y), sep=",", file=out)
