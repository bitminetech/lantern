#!/usr/bin/env python3
"""Deterministic sweeps, including crossing the end, limits and checked sums."""
import random
import sys

MASK = (1 << 64) - 1



def answer(data, minimal, legacy):
    count, start, used, first, slot, bal, due, seed, amount, mode, _ = data
    limit = 4 if minimal else 16
    visited = 0
    paid = []
    epoch = slot // (8 if minimal else 32)
    prior = [(start if mode else start+j, amount) for j in range(used)]
    status = 13 if used >= limit else 0
    index = start
    while not status and visited < min(count, 16 if minimal else 16384) and used+len(paid) < limit:
        if index >= count:
            status = 31
            break
        total = sum(v for k, v in prior+paid if (k & MASK) == index)
        if total > MASK:
            status = 4
            break
        rest = ((bal+3*index) & MASK)-total
        if rest < 0:
            status = 4
            break
        prefix = (seed+index) % 4
        cap = 2048000000000 if prefix == 2 else 32000000000
        due_now = ((due+index%4) & MASK) <= epoch
        if prefix == 1 or (prefix == 2 and not legacy):
            if not due_now:
                rest = rest-cap if index % 5 else 0
        else:
            rest = 0
        if rest > 0:
            if first+len(paid) == MASK:
                status = 4
                break
            paid.append((index, rest))
        index = (index+1) % count
        visited += 1
    return [status, visited, len(paid), *(w for pair in paid for w in pair), *([0]*(32-2*len(paid)))]


def rows():
    rng = random.Random(0x5A33)
    for i in range(128):
        count = rng.choice([0, 1, 2, 3, 5, 16, 17, 32, 63])
        start = rng.randrange(max(1, count)) if i % 9 else (count if i % 2 else MASK)
        used = rng.choice([0, 1, 2, 3, 4, 8, 14, 15, 16])
        first = rng.choice([0, MASK, MASK-1, MASK-15, rng.getrandbits(64)])
        slot = rng.choice([0, 8, 32, 33, MASK, rng.getrandbits(64)])
        bal = rng.choice([0, 1, MASK, rng.getrandbits(64)])
        due = rng.choice([0, 1, MASK, slot//32, slot//8])
        amount = rng.choice([0, 1, MASK, MASK//2+1, rng.getrandbits(64)])
        mode = i%2
        if i < 32:
            count, start, used, slot, first, bal, due = 20, 18, i%4, 128, MASK-i, 53, 0
        if 32 <= i < 40:
            count, start, used, slot, first, bal, due = 63, 60, 0, 0, 35, 19, 3
        if 40 <= i < 48:
            count, start, used, slot, first, bal, due, amount, mode = 4, 1, 2, 0, 0, 0, 7, MASK, 1
        if 48 <= i < 80:
            count, start, used, slot, first, due, amount = 63, 54, i % 3, 0, 0, 4, i
            bal = [32000000000, 2048000000000, MASK//2, 31999999994][i%4]
        if 80 <= i < 88:
            count, start, used, bal, amount = 8, 1, 1, 0, 100
        data = [count, start, used, first, slot, bal, due, rng.getrandbits(64), amount, mode, int(i%13 == 0)]
        yield data + [x for minimal in (False, True) for legacy in (True, False)
                      for x in answer(data, minimal, legacy)]


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii") as f:
        for row in rows():
            print(*row, file=f, sep=",")
