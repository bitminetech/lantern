#!/usr/bin/env python3
"""Project ETHLIB Store.scoreFromTally onto active store rows with optimistic invalidation."""
import random
import sys

MAX = (1 << 64) - 1


def score(nodes, members, target, selector):
    total = 0
    for msg_slot, j, balance, flags in members:
        if not flags & 1 or flags & 2 or j == MAX:
            continue
        slot, _, invalid, _, ancestor = nodes[j]
        status = 2 if selector == 3 or slot >= msg_slot else (flags >> 3) & 1
        if selector != 3 and ancestor != MAX and nodes[ancestor][2] == 1:
            continue
        if invalid and (selector == 3 or status == 1):
            continue
        while nodes[j][0] > nodes[target][0]:
            status = nodes[j][3]
            j = nodes[j][1]
            if j == MAX:
                return 33, 0
        if j == target and (selector >= 2 or selector == status):
            total += balance
    return (4, 0) if total > MAX else (0, total)


def cases():
    rng = random.Random(7732)
    edge = [0, 1, 2, 3, 32_000_000_000, 1 << 63, MAX - 1, MAX]
    for i in range(2048):
        n, count = rng.randrange(1, 4), rng.randrange(5)
        target, selector = rng.randrange(n), i % 4
        nodes = [(rng.choice(edge), rng.randrange(j) if j and rng.randrange(4) else MAX,
                  rng.randrange(2), rng.randrange(2), rng.choice([MAX, rng.randrange(n)]))
                 for j in range(n)]
        members = [(rng.choice(edge), rng.choice([MAX, rng.randrange(n)]), rng.choice(edge),
                    rng.choice([1, 9, 2, 0, rng.getrandbits(64)])) for _ in range(count)]
        if i < 512:
            n, target, count = 3, 0, 4
            nodes = [(0, MAX, 0, 0, MAX), (1, MAX if i & 4 else 0, 0, (i >> 3) & 1, MAX),
                     (2, 1, (i >> 4) & 1, 0, 0)]
            members = [(1, 0, MAX if i & 32 else 1, 1), (1, 0, 2, 1),
                       (1 if i & 64 else 3, 2, MAX, 9 if i & 128 else 1),
                       (3, 1, 9, 1 if i & 256 else 3)]
        code, value = score(nodes, members, target, selector)
        yield [target, selector, n, count, code, value,
               *(x for row in nodes + [(0, 0, 0, 0, 0)] * (3 - n) for x in row),
               *(x for row in members + [(0, 0, 0, 0)] * (4 - count) for x in row)]


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="\n") as output:
        for case in cases():
            print(*case, sep=",", file=output)
