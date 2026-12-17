"""Check null, cached, repeated and uncached proposer IDs with boundary use counts."""
from itertools import product
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        ids = (0, 1, 2, 2**63, 2**64 - 1)
        counts = (0, 1, 2, 2**63, 2**64 - 1)
        for state, a, b, n, m in product(ids, ids, ids, counts, counts):
            hit = state != 0 and state == a
            second = not hit and state != 0 and state == b
            print(state, a, n, b, m, max(n - hit, 0), max(m - second, 0),
                  0 if hit or second else state, sep=",", file=out)
