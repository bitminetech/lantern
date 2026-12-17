"""Close records for both halves of a generation-tagged connection ID."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for value in (*range(1024), *(1 << i for i in range(10, 64)), 2**64 - 1, 2**64 - 257):
            for conn in (value, value ^ (2**64 - 1)):
                for fill in (0, 0xa7, 255):
                    print(conn, fill, 24, 5, conn, 3, sep=",", file=out)
