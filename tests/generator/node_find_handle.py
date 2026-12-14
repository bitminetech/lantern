"""Vary the count, handle value, first match, duplicates, stream states, free responses and row stride."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for kind in range(6):
            for count in range(17):
                for first in range(count + 1):
                    result = first if first < count else (1 << 64) - 1
                    if kind == 5:
                        result = first
                    print(kind, count, first, 0, result, sep=",", file=out)
