"""Db envelope records near the exclusive end, segment changes, and uint64 limits."""
import random
import sys


def cases():
    rng = random.Random(0xE170)
    anchors = [0, 1, 8191, 8192, (1 << 30)-8, (1 << 30), (1 << 64)-32]
    for i in range(2048):
        first = anchors[i % 7] if i < 512 else rng.randrange(2**64 - 32)
        live = (i // 7) % 32
        end = first + live
        slot = [first, end, max(0, first-1), max(0, end-1), 0, 2**64-1,
                first + rng.randrange(max(1, live)), first + rng.randrange(max(1, live))][i % 8]
        word = [0, 1, 2, 1 << 44, rng.randrange(1 << 44), rng.randrange(1 << 64)][(i // 8) % 6]
        result = 0
        if first <= slot < end and word:
            result = ((1 << 63) | ((slot >> 13) << 44) | (word-1)) % (1 << 64)
        yield first, end, slot, word, result


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for row in cases():
            print(*row, sep=",", file=out)
