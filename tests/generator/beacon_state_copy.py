#!/usr/bin/env python3
"""Pair every layout case with a concrete copy capacity and new offsets."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from beacon_state_copy_size import vectors


def copies():
    for data in vectors():
        p, fork, k, fixed, count = data[:5]
        status, need = data[-2:]
        pos = fixed
        offsets = []
        for i in range(count):
            start = 15 + i * 10
            field, stride, room, width, floor, _, n, a, b, c = data[start:start + 10]
            used = stride * n if stride else a + b + c
            offsets.append(0 if status else pos)
            amount = max(floor, used + width * data[5 + room // 8])
            pos += (amount + 7) & ~7
        assert (pos >= 2**64 and status == 4) or pos == need
        if status or need > 8 * 1024**2:
            capacity = (8, fixed - 8, fixed, fixed + 512)[k % 4]
        else:
            capacity = (need, need + 24, need - 1, fixed, 8, need, need, need)[k % 8]
        yield (*data, capacity, status or int(capacity < need), *offsets)


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii") as output:
        for v in copies():
            print(*v, sep=",", file=output)
