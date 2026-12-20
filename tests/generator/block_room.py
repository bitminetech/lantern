#!/usr/bin/env python3
"""Block capacity probes. Each targeted shortfall leaves all existing entries intact."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "runner"))
from check_beacon_state_copy_size_linked import FORKS, descriptor


def vector(p, f, k):
    fixed, rows = descriptor(("mainnet", "minimal")[p], FORKS[f])
    registry = 0 if k == 0 else 8
    deposits = 0 if k == 0 else 16 if k == 31 else 8
    attestations = 0 if k == 0 else 128 if k == 31 and f < 5 else 4
    dep, withdraw, cons, builders = (0, 0, 0, 0) if not k or f < 5 else (7, 5, 2, 3 if f == 7 else 0)
    if k == 31 and f >= 5:
        dep, withdraw, builders = 8192, 16, 64 if f == 7 else 0
    if k == 30:
        dep = 0
    bid = 248 + 48 * (4096 if k == 31 else k % 9)
    add = {1: 1}
    if f < 6:
        add.update({i: deposits for i in range(2, 7 if f else 4)})
    if f >= 5:
        first = 8 if f == 7 else 9
        add.update({first: dep + cons + (deposits if f == 5 else 0),
                    first+1: withdraw, first+2: cons})
    if f == 7:
        add.update({11: builders, 12: 1})
    pos, triples, ok = fixed, [], True
    for i, (field, width, _, _, least, _) in enumerate(rows):
        count = registry if 2 <= i <= (6 if f else 3) else 0
        if i in add and i not in range(2, 7):
            count = k % 5
        used = count * width
        needed = max(least, used + add.get(i, 0) * width)
        if f == 0 and i in (4, 5):
            count = (k+i) % 4
            used = sum([176, 208, 240][:count])
            needed = used + attestations * 424
        if f == 7 and i == 13:
            used, needed = 248, bid
        if f == 7 and i == 14:
            needed = 48 * (4 if p else 16)
        space = (needed + 7) // 8 * 8
        if 1 <= k <= 15 and k == i and space >= used+8 and (i != 7 or f == 7):
            space -= 8
        if 16 <= k < 30:
            space += 8 * ((k+i) % 7)
        ok &= space >= needed
        triples.extend([field, pos, count])
        pos += space
    return [p, f, k, pos, len(rows), deposits, attestations, dep, withdraw, cons, builders,
            bid, *triples, int(not ok)]


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii") as output:
        for p in range(2):
            for f in range(8):
                for k in range(32):
                    print(*vector(p, f, k), sep=",", file=output)
