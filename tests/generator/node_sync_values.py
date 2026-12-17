"""Total active balance, base reward per increment, participant and proposer rewards."""
from math import isqrt
from pathlib import Path
import sys


def rows():
    maximum = (1 << 64) - 1
    unit = 10**9
    totals = {unit, maximum}
    for i in range(35):
        for d in (-1, 0, 1):
            for n in (unit * (1 << i), (1 << i)**2):
                if unit <= n + d <= maximum:
                    totals.add(n + d)
    for n in (7, 11, 14, 15, 16, 1001, 8192, 524288, 7340032):
        totals.add(unit*n)
    for total in sorted(totals):
        for rate in sorted({0, 1, 7, 8191, 8192, 524287, 524288, 2**21, 64*unit//isqrt(total)}):
            base = (total // unit) * rate
            row = [total, rate]
            for slots, members in ((32, 512), (8, 32)):
                reward = base * 2 // 64 // slots // members
                row.extend((reward, reward * 8 // (64-8)))
            yield row


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for row in rows():
            print(*row, sep=",", file=out)
