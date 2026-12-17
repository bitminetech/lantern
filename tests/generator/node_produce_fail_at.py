"""Stale and active engine failures, adjacent API operations and state words."""
from itertools import product
from pathlib import Path
import sys


if __name__ == "__main__":
    words = (0, 1, 2, 3, 4, 62, 63, 64, 258, 319, 2**32, 2**32 + 2,
             2**32 + 63, 2**63, 2**63 + 2, 2**64 - 1)
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for connection, op, member in product(words, repeat=3):
            code = 500 if connection != 0 and op == 63 and member == 2 else 0
            print(connection, op, member, code, sep=",", file=out)
