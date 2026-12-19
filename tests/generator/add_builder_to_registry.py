#!/usr/bin/env python3
"""Builder reuse, exact capacity, short append, and epoch boundaries."""
import random
import sys


def rows():
    rng = random.Random(0x8282)
    high = (1 << 64) - 1
    for i in range(128):
        count = (0, 1, 2, 3, 7, 13, 31, 63)[i % 8]
        free = (0, 88, 96, 104)[(i // 8) % 4]
        mode = i // 32
        due, zero = 0, high
        if mode == 1:
            due, zero = high, 1 << max(0, count - 1)
        if mode == 2:
            due, zero = rng.getrandbits(64), rng.getrandbits(64)
        if mode == 3:
            due, zero = high, high if i % 3 else 0
        state_slot = (0, 7, 8, 31, 32, high, rng.getrandbits(64))[i % 7]
        slot = (high, 0, 8, 32, rng.getrandbits(64))[i % 5]
        values = [rng.getrandbits(64) for _ in range(9)]
        values[-1] &= 0xffffffff
        amount = (0, high, rng.getrandbits(64))[i % 3]
        ver = (0, 1, 255, rng.randrange(256))[i % 4]
        idx = next((j for j in range(count) if (due & zero) >> j & 1), count)
        status = int(idx == count and free < 96)
        yield [state_slot, slot, amount, ver, count, free, due, zero, *values,
               idx, status, count + int(idx == count and not status), slot >> 5, slot >> 3]


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii") as f:
        for row in rows():
            print(*row, file=f, sep=",")
