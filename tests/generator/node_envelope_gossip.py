"""Block and envelope states, blob counts and wide column flags."""
from pathlib import Path
import sys


if __name__ == "__main__":
    high = 1 << 63
    limit = (1 << 64) - 1
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for block in (*range(6), high + 3, limit):
            for envelope in (*range(8), high):
                for blobs in (0, 1, 2, 6, 9, high, limit):
                    for data in (0, limit, high, high - 1, *(1 << i for i in range(64))):
                        take = block == 3 and envelope == 0
                        ready = blobs == 0 or data != 0
                        print(block, envelope, blobs, data, (block ^ envelope ^ blobs ^ data) & 255,
                              (1 if ready else 2) if take else 0, int(take and ready), sep=",", file=out)
