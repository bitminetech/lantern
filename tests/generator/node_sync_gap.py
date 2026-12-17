"""Vary slot boundaries, waiting and hashing states, missing results and duplicate matches."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for kind in range(4):
            for count in range(17):
                for first in range(count + 1):
                    for limit in (0, 1, 2**63 - 1, 2**63, 2**64 - 2, 2**64 - 1):
                        result = first if first < count and (kind % 2 == 1 or limit > 0) else (1 << 64) - 1
                        print(kind, count, first, limit, 0, result, sep=",", file=out)
