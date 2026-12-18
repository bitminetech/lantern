#!/usr/bin/env python3
"""Produce public copy layout, capacity and overflow cases for all forks."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "runner"))
from check_beacon_state_copy_size_linked import FORKS, descriptor


def cases(rows):
    yield [0]*10
    yield [1]*10
    for k in range(10):
        width = max((r[3] for r in rows if r[2] == 8*k), default=0)
        limit = (2**64-1)//max(1, width)
        for value in [limit, min(2**64-1, limit+1), max(0, limit-1), 7]:
            room = [0]*10
            room[k] = value
            yield room
    for k in range(6):
        yield [(k+1)*(j+3) for j in range(10)]


def vectors():
    for p, preset in enumerate(("mainnet", "minimal")):
        for f, fork in enumerate(FORKS):
            fixed, rows = descriptor(preset, fork)
            for k, room in enumerate(cases(rows)):
                total = fixed
                parts = []
                for j, row in enumerate(rows):
                    field, stride, offset, width, minimum, limit = row
                    count = (0, 1, 3, 7, 8, 9, 15, 17)[(k+j) % 8] if k else 0
                    sizes = [0, 0, 0]
                    if stride:
                        used = stride*count
                    else:
                        count = k % (4 if width else 2)
                        for i in range(count):
                            sizes[i] = (8, 40, 424)[(i+j+k) % 3] if width else (8, minimum, minimum+8)[k % 3]
                        used = sum(sizes)
                    parts.extend((*row, count, *sizes))
                    need = max(used + room[offset//8]*width, minimum)
                    total += (need + 7) & ~7
                yield (p, f, k, fixed, len(rows), *room, *parts, 4 if total >= 2**64 else 0,
                       0 if total >= 2**64 else total)


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii") as output:
        for v in vectors():
            print(*v, sep=",", file=output)
