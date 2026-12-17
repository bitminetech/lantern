"""Identity event header and complete preservation of the identity bytes."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for fill in range(256):
            for salt in (0, 1, 83, 255):
                print(fill, salt, 984, 12, 0, 960, 24, 936, sep=",", file=out)
