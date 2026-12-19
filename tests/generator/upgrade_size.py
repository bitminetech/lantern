#!/usr/bin/env python3
"""Produce fork upgrade, capacity and overflow cases for all forks."""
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
        for f, fork in enumerate(FORKS[1:], 1):
            pre, old = descriptor(preset, FORKS[f-1])
            fixed, rows = descriptor(preset, fork)
            for k in range(64):
                room = list(cases(rows))[k] if k < 48 else [0]*10
                old_counts = [(0, 1, 3, 7, 8, 9, 15, 17)[(k+j) % 8] for j in range(len(old))]
                n = (0, 1, 3, 7, 8, 9, 15, 17)[k % 8]
                old_counts[2:4] = [n]*2
                if f > 1:
                    old_counts[4:7] = [n]*3
                if f == 7:
                    old_counts[9] = n
                parts = []
                for j, (field, stride, _, _, minimum, _) in enumerate(old):
                    count = old_counts[j] if stride else int(minimum != 0)
                    parts.extend((field, stride or minimum, count))
                # Independently describe the content carried into the new fork.
                used = []
                for j, (_, stride, _, _, _, _) in enumerate(rows):
                    src = j + int(f == 7 and j >= 7)
                    count = n if f == 1 and j >= 4 else (old_counts[src] if src < len(old) else 0)
                    used.append(count*stride)
                base = fixed + sum((max(size, r[4])+7) & ~7 for size, r in zip(used, rows))
                if k >= 48:
                    room[6] = (2**64-1-base)//32
                    if k >= 56:
                        room[6] -= (n*(192 if f == 5 else 96)+31)//32
                total = fixed + sum((max(size + room[r[2]//8]*r[3], r[4])+7) & ~7
                                    for size, r in zip(used, rows))
                for i in range(n):
                    case = (k+i) % 6
                    if f == 5 and case in (0, 1, 4):
                        total += 192
                    if f == 7 and case in (0, 3):
                        total += 96
                yield (p, f, k, fixed, len(rows), *room, pre, len(old), *parts, 4 if total >= 2**64 else 0,
                       0 if total >= 2**64 else total)


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii") as output:
        for v in vectors():
            print(*v, sep=",", file=output)
