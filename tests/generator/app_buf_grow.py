"""Empty, partial and full tables through the maximum safe doubling."""
from pathlib import Path
import sys


if __name__ == "__main__":
    limit = ((1 << 64) - 1) // 48
    capacities = list(range(10)) + [(1 << k) + d for k in range(1, 59) for d in (-1, 0)] + [limit-1, limit]
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for capacity in capacities:
            for i in range(128):
                live = capacity * i // 127
                print(capacity, live, (capacity ^ i) & 255, live * 24, capacity * 48, sep=",", file=out)
