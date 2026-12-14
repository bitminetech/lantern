"""Exercise both cursor matches, precedence, miss and unsigned extremes."""

from itertools import product
from pathlib import Path
import sys


def main(path: Path) -> None:
    top = (1 << 64) - 1
    ids = (0, 1, 2, 2**32, 2**32 + 1, 2**63, top - 1, top)
    ends = ((0, top), (top, 0), (2**63, 2**63 + 1), (17, 17))
    with path.open("w", encoding="ascii", newline="") as output:
        for q, current, backfill, (ce, be) in product(ids, ids, ids, ends):
            lookup = {backfill: be, current: ce}
            print(q, current, ce, backfill, be, 0, lookup.get(q, 0), sep=",", file=output)


if __name__ == "__main__":
    main(Path(sys.argv[1]))
