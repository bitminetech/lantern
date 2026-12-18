#!/usr/bin/env python3
import csv
from itertools import product
from random import Random
import sys


def vectors():
    edge = [0, 1, 2**63 - 1, 2**63, 2**64 - 1]
    for n in range(5):
        yield from product(edge, repeat=n)
    rng = Random(1841)
    for n in [5, 6, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65,
              127, 128, 129, 255, 256, 257, 511, 512, 513, 1023, 1024]:
        yield [0] * n
        yield list(range(n))
        yield list(reversed(range(n)))
        yield [rng.choice(edge) for _ in range(n)]
        yield [rng.randrange(2**64) for _ in range(n)]
    for _ in range(118):
        yield [rng.randrange(2**64) for _ in range(rng.randrange(5, 128))]


if __name__ == "__main__":
    with open(sys.argv[1], "w", newline="") as f:
        writer = csv.writer(f, lineterminator=chr(10))
        for v in vectors():
            writer.writerow([len(v), *v, *sorted(v)])
