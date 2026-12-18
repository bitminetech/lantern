"""One spare segment, large gaps and the largest supported root table."""
from pathlib import Path
import sys


if __name__ == "__main__":
    limit = (1 << 49) - 3
    ends = list(range(30)) + [(1 << k) + d for k in range(1, 49) for d in (-1, 1)] + [limit-1, limit]
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for last in ends:
            for i in range(128):
                first = last * i // 127
                start = first * 8192
                print(last, first, (last ^ i) & 255, start, (last + 2) * 8192 - start, sep=",", file=out)
