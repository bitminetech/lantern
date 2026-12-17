"""Exhaust the decision flags with adjacent, nonadjacent and overflowing slots."""
from itertools import product
from pathlib import Path
import sys


def rows():
    limit = 2**64 - 1
    for head in (0, 1, 7, 31, 255, 2**32 - 1, 2**63 - 1, 2**63, limit - 1, limit):
        for requested in (0, head, (head + 1) & limit, (head + 2) & limit, limit):
            for full, late, missing in product(range(2), repeat=3):
                status = 4 if head == limit else 0
                answer = full if head + 1 != requested else full & (1 - late) & (1 - missing)
                yield head, requested, full, late, missing, status, answer if not status else 0


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for row in rows():
            print(*row, sep=",", file=out)
