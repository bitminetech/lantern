"""Block and envelope states, fork boundaries and wide availability masks."""
from pathlib import Path
import sys


if __name__ == "__main__":
    high = 1 << 63
    limit = (1 << 64) - 1
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for block in (*range(6), high + 4, limit):
            for envelope in (*range(8), high):
                for fork in (0, 5, 6, 7, 8, high, limit):
                    for data in (0, limit, high, high - 1, *(1 << i for i in range(64))):
                        take = block != 4 and envelope in (0, 7) and fork >= 7
                        print(block, envelope, fork, data, (block ^ envelope ^ fork ^ data) & 255,
                              (1 if data else 2) if take else 0, int(take and data != 0), sep=",", file=out)
