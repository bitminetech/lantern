"""Exercise all initial fill bytes and check every output word."""
from pathlib import Path
import sys


if __name__ == "__main__":
    words = [560 if i in (0, 56) else 0 for i in range(70)]
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for fill in range(256):
            print(fill, 0, *words, sep=",", file=out)
