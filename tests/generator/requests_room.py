"""Below, at and above each append boundary, including large starting offsets."""
import itertools
from pathlib import Path
import sys


def queries():
    widths = (192, 24, 16, 72)
    for counts in [(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (7, 2, 2, 3),
                   (8192, 16, 2, 64), ((1 << 56)-1, 16, 2, 64)]:
        deposits, withdrawals, switches, extra = counts
        demand = [deposits+switches+extra, withdrawals, switches, 1]
        for gap in itertools.product((-8, 0, 8), repeat=len(widths)):
            for high in (False, True):
                used = [i+1 if high else 0 for i in range(len(widths))]
                capacity = [max(n*w, (n+k)*w+g) for n, k, w, g in zip(used, demand, widths, gap)]
                offset = (1 << 64)-8-sum(capacity) if high else 0
                fields = []
                short = False
                for n, k, w, span in zip(used, demand, widths, capacity):
                    fields.extend([offset, n])
                    short |= span//w-n < k
                    offset += span
                yield *fields[:6], fields[6], *fields[6:], offset, *counts, int(short)


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for row in queries():
            print(*row, sep=",", file=out)
