#!/usr/bin/env python3
"""Deterministic sweeps, including repeated requests, future entries, limits and checked sums."""
import random
import sys

MASK = (1 << 64) - 1



def answer(data, minimal):
    count, start, used, first, slot, bal, due, seed, amount, mode, _, queue, requested = data
    limit = min(used + (2 if minimal else 8), 3 if minimal else 15)
    visited = 0
    paid = []
    epoch = slot // (8 if minimal else 32)
    prior = [(start if mode else start+j, amount) for j in range(used)]
    status = 13 if used > limit else 0
    while not status and visited < queue and used+len(paid) < limit:
        if ((due+visited%4) & MASK) > epoch:
            break
        index = (start+(0 if mode else visited)) & MASK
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
        if index % 5 != 0 and index % 7 != 0 and rest > 32000000000:
            rest = min(rest-32000000000, (requested+visited) & MASK)
            if first+len(paid) == MASK:
                status = 4
                break
            paid.append((index, rest))
        visited += 1
    return [status, visited, len(paid), *(w for pair in paid for w in pair), *([0]*(16-2*len(paid)))]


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
        queue = rng.choice([0,1,2,4,17,63])
        requested = rng.choice([0,1,MASK,MASK-1,rng.getrandbits(64)])
        if i < 32:
            count, start, used, slot, first, due, amount = 63, 1, i%4, 128, MASK-i, 0, 0
            bal, requested, queue = 64000000000, i*1000, 24
        elif i < 48:
            count, start, used, slot, first, due, amount = 16, i%8, 0, 64, 0, i%5, 0
            bal, requested, queue = 32000000000+i%3, i%4, 24
        elif i < 64:
            count, start, used, slot, first, due, mode = 8, 1, 2, 0, 0, 0, 1
            bal, amount, queue = 7, [1,10,MASK,MASK//2+1][i%4], 6
        elif i < 88:
            count, start, used, slot, first, due, amount = 63, 1, i%16, 1024, 0, 0, 0
            bal, requested, queue = MASK//2, MASK, 63
        elif i < 96:
            count, start, used, slot, first, due, queue = 1, i, 0, 0, 0, i%2, 3
        data = [count, start, used, first, slot, bal, due, rng.getrandbits(64), amount, mode,
                int(i%13 == 0), queue, requested]
        yield data + answer(data, False) + answer(data, True)


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii") as f:
        for row in rows():
            print(*row, file=f, sep=",")
