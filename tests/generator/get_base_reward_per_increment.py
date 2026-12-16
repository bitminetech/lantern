"""Base reward boundaries, participation, capacity and checked addition."""
import math
import sys


def cases():
    top = 2**64 - 1
    values = [0, 1, 999_999_999, 1_000_000_000, top - 1, top]
    for root in (31_623, 100_000, 2**20, 2**31, 2**32 - 1):
        values.extend(root * root + d for d in (-1, 0, 1))
    masks = [(0, 0, 0), (1, 0, 1), (2, 1, 2), (2, top, 2), (2, top, 1), (2, top, 3)]
    for value in values:
        for count, second, epoch in masks:
            required = 32 + 8 * count
            total = (value if count else 0) + (second if count == 2 and epoch == 2 else 0)
            for room in (8, required - 1, required, 80):
                status = 1 if room < required else 4 if total > top else 0
                reward = 0 if status else 64_000_000_000 // math.isqrt(max(total, 10**9))
                yield count, value, second, epoch, room, status, reward


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for row in cases():
            print(*row, sep=",", file=out)
