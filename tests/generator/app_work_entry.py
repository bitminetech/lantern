"""First hits, duplicate ids, absent references and missing work buffers."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for kind in range(6):
            for count in range(17):
                for first in range(count + 1):
                    result = first + 1 if first < count else (1 << 64) - 1
                    if kind % 3 == 0:
                        result = 0
                    print(kind, count, first, 0, result, sep=",", file=out)
