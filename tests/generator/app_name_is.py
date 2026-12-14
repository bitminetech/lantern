"""All length pairs through 32 bytes and a mismatch in each bit of a 32-byte string."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for left in range(33):
            for right in range(33):
                print(0, left, right, (left * 37 + right) % 256, 0, int(left == right), sep=",", file=out)
        for bit in range(256):
            print(1, 32, 32, bit, 0, 0, sep=",", file=out)
