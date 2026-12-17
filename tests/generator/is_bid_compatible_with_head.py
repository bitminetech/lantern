"""Every combination of the eight resolved Gloas predicates, including ignored inputs."""
from itertools import product
from pathlib import Path
import sys


def rows():
    for fields in product(range(2), repeat=8):
        parent, payload, adjacent, late, equiv, head, full, block = fields
        if parent and payload:
            answer = adjacent and (late or equiv)
        elif head:
            answer = block if full else payload
        else:
            answer = 0
        yield *fields, 0, answer


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for row in rows():
            print(*row, sep=",", file=out)
