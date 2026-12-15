"""Circular peer search, including wraparound and unsigned slot extremes."""
from random import Random
import sys


def vectors():
    rng = Random(10124)
    top = (1 << 64) - 1
    for count in (0, 1, 2, 5, 11):
        for start in (0, 1, 4, 5, 11, 12345, 1 << 63, top):
            for mask in (1, 5, 0, top):
                for case in range(12):
                    digest = rng.getrandbits(32)
                    slot = (0, 8, 1 << 63, top)[case % 4]
                    limit = top if case in (1, 5, 8) else slot
                    rows, matches = [], []
                    for i in range(count):
                        flags, fork, head, earliest = mask, digest, slot, limit
                        test = (case if case < 6 else rng.randrange(6))
                        if test == 0:
                            flags ^= 1
                        elif test == 1:
                            flags ^= 4
                        elif test == 2:
                            fork ^= 1
                        elif test == 3:
                            head = (slot - 1) & top
                        elif test == 4:
                            earliest = (limit + 1) & top
                        if case == 11 and i == (start - 1) % count:
                            flags, fork, head, earliest = top, digest, top, 0
                        if flags & mask == mask and digest == fork and head >= slot and earliest <= limit:
                            matches.append(i)
                        rows.extend([top, top, flags, fork] + [top] * 9 + [head, earliest] + [top] * 15)
                    winner = min(matches, key=lambda i: (i - start) % count, default=top)
                    yield [count, start, mask, digest, slot, limit] + rows + [winner]


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for vector in vectors():
            print(*vector, sep=",", file=out)
