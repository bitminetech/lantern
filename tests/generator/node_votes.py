"""Both queue caps, every one-bit input and varied prior output bytes."""
from pathlib import Path
import sys


if __name__ == "__main__":
    values = (0, 1, 2, 3, 4, 7, 8, 9, 126, 127, 128, 129, 130, 255, 256, 65535,
              (1 << 32) - 1, (1 << 32) + 1, (1 << 32) + 2, (1 << 32) + 127,
              (1 << 63) - 1, (1 << 63) + 1, (1 << 64) - 2, (1 << 64) - 1,
              *(1 << i for i in range(64)))
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for slash in values:
            for att in values:
                for fill in (0, 255, (slash ^ att) & 255):
                    print(slash, att, fill, min(att, 128), min(slash, 2), sep=",", file=out)
