"""Every combination of the five resolved Gloas predicates, including ignored inputs."""
from itertools import product
from pathlib import Path
import sys


def rows():
    for verified, timely, available, child, full in product(range(2), repeat=5):
        answer = 0
        if verified:
            if timely and available:
                answer = 1
            elif not child:
                answer = 1
            else:
                answer = full
        yield verified, timely, available, child, full, 0, answer


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for row in rows():
            print(*row, sep=",", file=out)
