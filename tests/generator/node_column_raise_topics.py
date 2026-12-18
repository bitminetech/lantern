"""Subnets shared by many columns, half boundaries and arbitrary mask pairs."""
from pathlib import Path
import sys


if __name__ == "__main__":
    full = (1 << 64) - 1
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        def emit(a, b, c, d):
            print(a, b, c, d, (a ^ b ^ c ^ d) & 255, a & ~b, c & ~d, sep=",", file=out)

        for i in range(64):
            values = (0, full, 1 << i, full ^ (1 << i), 0xaaaaaaaaaaaaaaaa)
            for a in values:
                for b in values:
                    for c in values:
                        for d in values:
                            emit(a, b, c, d)
