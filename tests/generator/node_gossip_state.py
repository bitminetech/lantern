"""Key differences, duplicate and absent IDs, busy and available records."""
from itertools import product
from pathlib import Path
import sys


if __name__ == "__main__":
    high = 1 << 63
    limit = (1 << 64) - 1
    ids = (0, 1, high, limit)
    diffs = (0, 1, 2, 4, 8, high, high + 1, limit)
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for d, e, a, b, u, v in product(diffs, diffs, ids, ids, ids, ids):
            reused = a if not d and a else b if not e else 0
            vacant = 0 if not u else 1 if not v else 2
            print(d, a, e, b, u, v, (d ^ a ^ b ^ u ^ v) & 255,
                  reused, vacant, sep=",", file=out)
