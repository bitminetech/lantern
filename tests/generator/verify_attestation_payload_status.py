"""Check every Gloas payload path, including status precedence and u64 boundaries."""
from itertools import product
from pathlib import Path
import sys


def outcome(block, slot, index, verified, status):
    if index == 0:
        return 0
    if block == slot:
        return 45
    if index != 1:
        return 0
    if not verified or status == 2:
        return 44
    return 45 if status == 1 else 0


if __name__ == "__main__":
    top = (1 << 64) - 1
    slots = [0, 1, 1 << 63, top]
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for row in product(slots, slots, [0, 1, 2, top], [0, 1, top], [0, 1, 2, top]):
            print(*row, outcome(*row), sep=",", file=out)
