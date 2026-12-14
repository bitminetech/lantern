#!/usr/bin/env python3
"""StoreRoom sizes at both sides of every product and addition boundary."""

from pathlib import Path
import random
import sys

LIMIT = 1 << 64


def around(value):
    return range(max(0, value - 2), min(LIMIT, value + 3))


def cases(stride):
    yield from [(0, 0), (1, 0), (0, 1), (4096, 4096), (LIMIT - 1, LIMIT - 1)]
    for nodes in (0, 1, 4096, *(LIMIT // stride - k for k in range(12))):
        for header in (0, 2224):
            for validators in around((LIMIT - header - nodes * stride) // 32):
                yield nodes, validators
    for validators in (0, 1, 4096, 1 << 40, *(LIMIT // 32 - k for k in range(80))):
        for header in (0, 2224):
            for nodes in around((LIMIT - header - validators * 32) // stride):
                yield nodes, validators
    rng = random.Random(stride)
    for _ in range(256):
        n = rng.randrange(LIMIT // stride)
        yield n, rng.randrange(LIMIT // 32)
        yield rng.randrange(LIMIT), rng.randrange(LIMIT)
        for header in (0, 2224):
            yield from ((n, v) for v in around((LIMIT - header - n * stride) // 32))


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="\n") as out:
        for preset, stride in enumerate((576, 328)):
            for nodes, validators in sorted(set(cases(stride))):
                size = 2224 + nodes * stride + validators * 32
                status, value = (0, size) if size < LIMIT else (4, 0)
                print(preset, nodes, validators, status, value, sep=",", file=out)
