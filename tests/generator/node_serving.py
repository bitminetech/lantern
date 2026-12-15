"""Check live stream suffixes independently, with inactive storage poisoned."""
from random import Random
import sys


def vectors():
    rng = Random(10351)
    top = (1 << 64) - 1
    for key in [0, 1, 42, 1 << 63, top]:
        for cap in (0, 1, 2, 7, 16):
            for count in (0, 1, 2, 5):
                for case in range(16):
                    rows = []
                    found = False
                    for index in range(count):
                        last = index == count - 1
                        status = [3, 4, 2, 5, top, 0, 4, 3, 3, 4, 3, 4, 4, 3, 3, 4][case] if last else rng.choice([0, 1, 3, 4, 5])
                        start = [0, 0, 0, 0, 0, 0, 1, cap, top, 1, 2, 3, 7, 0, 0, 0][case] if last else 1
                        length = cap if case != 15 else max(0, cap - 1)
                        ids = [rng.getrandbits(64) for _ in range(cap)]
                        if ids:
                            ids[-1 if case in [1, 9, 10, 11, 12, 15] else 0] = key
                            if case == 13:
                                ids = [key] * cap
                            if case == 14 and last:
                                ids = [key ^ 1] * cap
                        if status in (3, 4):
                            found |= key != 0 and key in ids[start:length]
                            used = 8 * length
                        else:
                            used = top
                        rows.extend([top] * 4 + [status, start] + [top] * 4 + [used] + ids)
                    yield [key, count, top, top, 88 + 8 * cap] + rows + [int(found)]


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for vector in vectors():
            print(*vector, sep=",", file=out)
