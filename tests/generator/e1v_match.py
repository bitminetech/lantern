"""Exercise each key byte, equality and aliasing for the Eth1 vote comparator."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for offset in range(72):
            for mask in (1, 128):
                print(0, offset, mask, 0, 0, sep=",", file=out)
        for offset in (72, 73):
            print(0, offset, 0, 0, 1, sep=",", file=out)
