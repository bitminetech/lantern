"""Exercise every row bit and mixed patterns at several append positions."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for i in range(1056):
            roots = [112, 120, 256, 504][i % 4]
            count = [0, 1, 7, 24][i // 4 % 4]
            print(roots, count, i, count + 1, sep=",", file=out)
