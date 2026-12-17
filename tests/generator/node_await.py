"""Block availability across the fork boundary with arbitrary missing flags."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for fork in (*range(12), 1 << 32, 1 << 63, (1 << 64) - 1):
            for missing in (0, (1 << 64) - 1, *(1 << i for i in range(64))):
                for fill in (0, 0xa7, 255):
                    blocked = fork < 7 and missing != 0
                    print(fork, missing, fill, 6 if blocked else 1, int(not blocked), sep=",", file=out)
