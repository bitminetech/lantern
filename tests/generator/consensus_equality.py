"""Flip low and high bits in each byte, compare equal copies and alias inputs."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for tag, size in enumerate((72, 128)):
            for offset in range(size):
                for mask in (1, 128):
                    print(tag, offset, mask, 0, 0, sep=",", file=out)
            for offset in (size, size + 1):
                print(tag, offset, 0, 0, 1, sep=",", file=out)
