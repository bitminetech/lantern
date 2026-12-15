"""Independent free capacities and tails across the five validator lists."""
import itertools
from pathlib import Path
import sys


def queries():
    widths = (128, 8, 1, 1, 8)
    limit = (1 << 64) - 1
    for choice in itertools.product(range(4), repeat=5):
        for used in (0, 1, 127):
            fields = []
            room = []
            for k, w in zip(choice, widths):
                span = (used*w, (used+1)*w, (used+8)*w-1, limit)[k]
                start = limit-span if used else 0
                fields.extend([start, used, start+span])
                room.append(span//w-used)
            yield *fields, min(room)
    for n in (0, 1, 100, 1 << 48):
        for a, b in itertools.product((0, 1, 4, 123), repeat=2):
            validators = [0, n, (n+a)*128]
            balances = [0, n, (n+b)*8]
            yield *validators, *balances, *(validators*3), min(a, b)


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for row in queries():
            print(*row, sep=",", file=out)
