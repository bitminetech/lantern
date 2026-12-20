#!/usr/bin/env python3
"""Generate finalized-root graphs and independently enumerate surviving descendants."""

import csv
import random
import sys

NONE = 2**64-1
ROWS = 10
VOTES = 12


def cases():
    rng = random.Random(0x107eb10c)
    for preset in (0, 1):
        for k in range(512):
            n, v = rng.randrange(ROWS+1), rng.randrange(VOTES+1)
            need = 1048576 + 24 + 8*n
            capacity = [8, need-1, need-8, need, need+16, need+55][k % 6] if k % 12 < 6 else need+(k % 8)
            keys = list(range(1, ROWS+1))
            if n > 1 and k % 5 == 0:
                keys[n-1] = keys[0]
            key = keys[rng.randrange(n)] if n and k % 7 else ROWS+1
            parent = [rng.randrange(i) if i and k % 9 and rng.randrange(6) else NONE for i in range(ROWS)]
            payload = [rng.choice([NONE, parent[i], rng.randrange(i) if i else NONE]) for i in range(ROWS)]
            latest = [rng.choice([NONE, rng.randrange(n) if n else NONE]) for _ in range(VOTES)]
            f = max((i for i in range(n) if keys[i] == key), default=NONE)

            def reaches(i):
                while i != NONE and i != f:
                    i = parent[i]
                return f != NONE and i == f

            kept = [i for i in range(n) if reaches(i)]
            mapping = [kept.index(i) if i in kept else NONE for i in range(ROWS)]
            status = 1 if capacity < need else 33 if f == NONE else 0
            yield [preset, n, v, capacity, key, status, f, len(kept),
                   *keys, *parent, *payload, *latest, *mapping]


if __name__ == "__main__":
    with open(sys.argv[1], "w", newline="", encoding="ascii") as output:
        csv.writer(output, lineterminator="\n").writerows(cases())
