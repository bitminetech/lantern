"""Full and spare Seen tables, duplicate roots, and each possible differing bit."""
from pathlib import Path
import sys


def vectors():
    mask = (1 << 64) - 1
    cases = [(n, i, (n * 17 + i) % 256) for n in range(17) for i in range(n + 1)]
    cases.extend((2, 1, bit) for bit in range(256))
    for count, first, bit in cases:
        for spare in (0, 1):
            for slack in (0, 40):
                blocks = 112 + bit % 4 * 8
                roots = blocks + (count + spare) * 48 + slack
                payload = (0, 1, 2, mask)[bit % 4]
                slot = (mask - count, 0, 1 << 63, mask)[bit % 4]
                status = int(first == count and not spare)
                yield count, first, bit, blocks, roots, payload, slot, status


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii") as out:
        for case in vectors():
            print(*case, sep=",", file=out)
