"""Cover all 256 possible prefixes and every builder count up to 16 deposits."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for prefix in range(256):
            print(1, 0, prefix, 255 - prefix, 0, int(prefix == 0xb0), sep=",", file=out)
        for count in range(17):
            for split in range(count + 1):
                print(count, split, 0xb1, 0xb0, 0, split, sep=",", file=out)
