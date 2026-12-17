"""Envelope imports across payload decisions, old states and opaque IDs."""
from itertools import product
from pathlib import Path
import sys


if __name__ == "__main__":
    values = (0, 1, 2, 5, 2**63, 2**64 - 1)
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for status, state, envelope, old, marker in product(values, values, values, values, (0, 3, 5, 7)):
            print(status, state, envelope, old, marker, status, 5, state, envelope, sep=",", file=out)
