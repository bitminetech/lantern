"""Vary the first match, repeated keys, empty tables and each differing block root bit."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for kind in range(2):
            for rows in range(17):
                for first in range(rows + 1):
                    result = sum(kind == 0 or i % 3 == 1 for i in range(first, rows))
                    print(kind, rows, first, (rows * 17 + first) % 256, 0, result, sep=",", file=out)
            for bit in range(256):
                print(kind, 2, 1, bit, 0, 1, sep=",", file=out)
