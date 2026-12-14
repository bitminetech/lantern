"""Committee sizes, percentage rounding and checked-product boundaries."""
from pathlib import Path
import sys


MAX = 2**64 - 1


def result(total, percent, slots):
    product = total // slots * percent
    return (4, 0) if product > MAX else (0, product // 100)


def cases():
    for i in range(64):
        for slots in (8, 32):
            for percent in (0, 1, 20, 40, 99, 100, 101, MAX):
                yield i * slots + i % slots, percent
    for percent in (1, 7, 8, 9, 31, 32, 33, 40, 100, 101, 65535, 2**32, 2**63, MAX):
        for slots in (8, 32):
            limit = min(MAX, (MAX // percent + 1) * slots)
            for delta in (-slots, -1, 0, 1, slots):
                yield max(0, min(MAX, limit + delta)), percent


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for total, percent in cases():
            print(total, percent, *result(total, percent, 32), *result(total, percent, 8), sep=",", file=out)
