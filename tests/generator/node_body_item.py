"""Signed block SSZ field and item boundaries, including truncated, unaligned and reversed offsets."""
from pathlib import Path
import random
import sys


def cases():
    rng = random.Random(381)
    last = 2**32 - 1
    for k in range(16384):
        s = (24, 32, 40, 128)[k % 4]
        field = (k // 4 % 2) * 4
        n = rng.choice((0, 183, 184, 215, 216, 399, 400, 401, 500, 1024, 2048)) if k < 2048 else 1024
        msg = rng.choice((0, 1, 100, 101, 103, 104, n, last)) if k < 2048 else 100 + k % 8
        body = rng.choice((0, 84, 88, 89, n, last)) if k < 2048 else 84 + k % 7
        start = rng.choice((216, 217, 218, 225, 256))
        room = n - msg - body
        end = rng.choice((0, start-1, start, start+1, start+3, start+4, start+17, start+70,
                          max(0, room), max(0, room+1), last)) if k < 6144 else start+256
        first = rng.choice((0, 1, 2, 3, 4, 5, 8, 12, 16, 17, 20, 68, 256, 260, last)) if k < 9216 else 16
        offsets = [first] + [rng.choice((0, 1, 16, 17, 47, 52, 128, 255, 256, 257, last)) for _ in range(3)]
        idx = rng.choice((0, 1, 2, 3, 4, 17, 2**64-1)) if k < 9216 else k % 4
        count = pos = length = 0
        valid = n >= 184 and msg + 88 <= n and room >= 216 and start <= end <= room
        size = end - start
        if valid and size:
            valid = 0 < first <= size and first % 4 == 0
            if valid:
                count = first // 4
                if idx < count:
                    def at(i):
                        return offsets[i] if i < 4 else 0x6d6d6d6d
                    lo = at(idx)
                    hi = at(idx+1) if idx+1 < count else size
                    valid = lo <= hi <= size
                    if valid:
                        pos, length = s + msg + body + start + lo, hi - lo
        yield (s, n, msg, body, field, start, end, *offsets, idx, 0 if valid else 2**64-1, count, pos, length)


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for row in cases():
            print(*row, sep=",", file=out)
