#!/usr/bin/env python3
import csv
from random import Random
import sys

MAX = (1 << 64) - 1


def vectors():
    rng = Random(620)
    for k in range(128):
        epoch = [0, 1, 7, (1 << 59) - 1, 2048][k % 5]
        size = k % 8
        count = [size, size + 1, 8, 0, max(0, size-1)][(k // 8) % 5]
        vals = []
        for i in range(size):
            amount = rng.choice([0, 1, 999999999, 1000000000, 32000000000, MAX, MAX-1])
            start = rng.choice([0, epoch, epoch+1])
            end = rng.choice([epoch, epoch+1, MAX])
            slash = rng.randrange(2)
            if k < 16:
                start, end, slash = epoch, MAX, 0
                amount = MAX if i == 0 else 1
            if k in (17, 18, 19):
                start, end, slash = epoch, MAX, 0
                amount = 999999999 if i == 0 else 1
            vals.append((amount, start, end, slash))
        flags = [rng.randrange(32) for _ in range(count)]
        active = [start <= epoch < end and not slash for _, start, end, slash in vals]
        total = sum(row[0] for i, row in enumerate(vals) if active[i])
        status = 1 if size > count else 4 if total > MAX else 0
        expected = []
        if status == 0:
            for j, f in enumerate(flags):
                extra = 4 + int(active[j]) if j < size else 0
                expected.extend([vals[j][0] if j < size else 0, (f & 26) | extra])
        yield [epoch, size, count, status, max(total, 1000000000) if not status else 0,
               *(w for row in vals for w in row), *flags, *expected]


if __name__ == "__main__":
    with open(sys.argv[1], "w", newline="") as f:
        csv.writer(f, lineterminator=chr(10)).writerows(vectors())
