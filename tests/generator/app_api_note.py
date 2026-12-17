"""API sent and closed events with full-width connection identifiers."""
from pathlib import Path
import sys


def rows():
    for value in (*range(1024), *(1 << i for i in range(10, 64)), 2**64 - 1, 2**64 - 257):
        for event in (13, 14):
            for fill in (0, 0xa7, 255):
                yield event, value, fill, 24, event, value


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for row in rows():
            print(*row, sep=",", file=out)
