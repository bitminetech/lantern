"""Selected validator, activation boundaries, Phase 0 proposer share and failure paths."""
import math
import sys


def cases():
    top = 2**64 - 1
    values = [0, 1, 999_999_999, 1_000_000_000, 1_000_000_001, 31_999_999_999, 32_000_000_000]
    for value in values:
        for other in (0, 1, 10**9, 10**10 - 1, top):
            for index, epoch in ((0, 2), (1, 1), (1, 2), (1, 3)):
                x, y = (value, other) if not index else (other, value)
                total = x + (y if epoch == 2 else 0)
                for room in (8, 47, 48, 80):
                    status = 1 if room < 48 else 4 if total > top else 0
                    root = math.isqrt(max(total, 10**9))
                    share = 0 if status else value * 64 // root // 4 // 8
                    yield index, x, y, epoch, room, status, share


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for row in cases():
            print(*row, sep=",", file=out)
