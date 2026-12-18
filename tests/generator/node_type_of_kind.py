"""Exercise all kinds with displacements spanning the entire word."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for kind in range(34):
            for n in range(256):
                tag = n * 0x9e3779b97f4a7c15 % 2**64
                if n < 3:
                    tag = (0, 48, 2**64 - 1)[n] ^ (kind * 257)
                print(kind, tag, n, tag ^ (kind * 257), sep=",", file=out)
