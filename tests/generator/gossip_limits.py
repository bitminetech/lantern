"""Every pattern of over-limit fields, plus independent 64-bit boundaries."""
from pathlib import Path
import sys


def cases(limits):
    for mask in range(1 << len(limits)):
        yield [x + ((mask >> i) & 1) for i, x in enumerate(limits)]
    for i, limit in enumerate(limits):
        for x in (0, max(0, limit - 1), limit, limit + 1, 1 << 32, 1 << 63, (1 << 64) - 1):
            row = [0] * len(limits)
            row[i] = x
            yield row


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for tag, limits in enumerate(([16, 2, 64, 16], [16, 1, 8, 0, 16, 16, 4])):
            for row in cases(limits):
                status = 45 if any(x > y for x, y in zip(row, limits)) else 0
                print(tag, *row, *([0] * (7 - len(row))), status, sep=",", file=out)
