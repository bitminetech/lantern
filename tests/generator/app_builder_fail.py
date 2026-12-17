"""All low ten bits and every high bit of the public builder call word."""
from pathlib import Path
import sys


def rows():
    for value in (*range(1024), *(1 << i for i in range(10, 64)), 2**64 - 1, 2**64 - 257):
        for fill in (0, 0xa7, 255):
            yield value, fill, 24, 15, value | 256


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for row in rows():
            print(*row, sep=",", file=out)
