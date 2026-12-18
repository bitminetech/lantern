#!/usr/bin/env python3
"""Exercise aligned strides, embedded lists, response slots and short node capacities."""
from pathlib import Path
import random
import sys


def align(n):
    return (n + 7) & ~7


def rows():
    rng = random.Random(0x4E6F6465)
    offsets = [64, 80, 96, 120, 136, 224, 256, 3592, 3664, 4240, 152, 408, 464,
               5688, 5704, 5720, 5736, 5944]
    for index in range(128):
        r = [0 if index < 16 else rng.randrange(7) for _ in range(19)]
        r[11] = 1 << (index % 7)
        r[17] = index % 16
        for j in (5, 6, 9, 18):
            r[j] = index if index < 16 else rng.randrange(256)
        if index == 126:
            r[5] = r[18] = 2**32-1
        if index == 127:
            r[6] = 2**63
        stride = align(88+r[5])
        response = align(32+r[18])
        lengths = [248*r[0], 48*r[1], 96*r[2], 240*r[3], stride*r[4], 96*r[7],
                   72*r[8], 720*r[12], 96*r[13], 136*r[14], align(24+r[6]),
                   align(24+r[9]), 64+104*r[10]+8*r[11], 88*r[15], 200*r[16],
                   32*r[16], 48*r[16], r[17]*response]
        cursor = 6272
        fields = [168, stride]
        for j, (d, n) in enumerate(zip(offsets, lengths)):
            if j == 17:
                fields.extend([5960, response])
            count = r[17] if j == 17 else int(j in (10, 11, 12))
            fields.extend([d, cursor, d+8, count])
            if j in (10, 11, 12):
                fields.extend([cursor, n])
                if j != 12:
                    fields.extend([cursor+8, 24, cursor+16, 0])
            cursor += n
        for capacity in (8, 6272, cursor-8, cursor-1, cursor, cursor+73, 65536):
            size = min(capacity, 65536)
            yield [*r, cursor, size, int(size < cursor), *fields]


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for row in rows():
            print(*row, sep=",", file=out)
