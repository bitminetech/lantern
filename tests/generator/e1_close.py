"""Check small cursor offsets and the largest offsets below powers of two from 2^33 to 2^64."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for end in range(24, 385):
            print(end, 0, 24, end - 24, sep=",", file=out)
        for bit in range(33, 65):
            for delta in (2, 1):
                end = (1 << bit) - delta
                print(end, 0, 24, end - 24, sep=",", file=out)
