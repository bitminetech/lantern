#!/usr/bin/env python3
"""Store relocation, capacity and checked-arithmetic boundaries."""

from pathlib import Path
import sys


def cases(stride):
    for i in range(32):
        blocks, count = i % 8, (i * 3) % 13
        nodes, validators = blocks + i % 3, count + i % 5
        required = 2224 + nodes * stride + validators * 32
        yield blocks, count, blocks, count, 2224 + blocks * stride + count * 32
        for capacity in (8, required - 1, required, required + 64):
            yield blocks, count, nodes, validators, capacity
        yield blocks + 1, count, blocks, validators, required + 64
        yield blocks, count + 1, nodes, count, required + 64
        limit = 1 << 64
        for value in ((limit - 2224) // stride, (limit - 2224) // stride + 1,
                      limit // stride, limit // stride + 1, limit - 1):
            yield blocks, count, value, validators, required
        for value in (limit // 32 - 1, limit // 32, limit - 1):
            yield blocks, count, nodes, value, required


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="\n") as out:
        for preset, stride in enumerate((576, 328)):
            for k, (b, c, n, v, cap) in enumerate(cases(stride)):
                ok = b <= n and c <= v and 2224 + n * stride + v * 32 <= cap
                print(preset, b, c, n, v, cap, k % 5, k % 7, int(not ok), sep=",", file=out)
