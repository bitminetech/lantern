"""Exercise Db open addressing with independent byte comparisons."""
from random import Random
import sys


def vectors():
    rng = Random(732196)
    top = (1 << 64) - 1
    for count in (1, 2, 4, 8, 16, 32):
        for start in (0, 1, count - 1, count, 127, 1 << 63, top - 1, top):
            for case in range(32):
                key = [start] + [rng.getrandbits(64) for _ in range(3)]
                roots = 64 + count * 104
                extent = roots + count * 8
                buckets = [0] * count
                slots = [[0] * 13 for _ in range(count)]
                order = list(range(count))
                rng.shuffle(order)
                length = (0, 1, count // 2, count, count, count, count, count)[case % 8]
                win = (0, max(0, length - 1), count, length // 2)[case // 8]
                for distance in range(length):
                    row = order[distance]
                    root = key.copy()
                    if distance != win:
                        limb = (case + distance) % 4
                        root[limb] ^= 1 << (63 if limb == 0 else rng.randrange(64))
                    slots[row] = root + [1] + [top] * 8
                    buckets[(start + distance) % count] = row + 1
                first = (0, 1, 2**32 - 1, 2**63, top - count, rng.randrange(top - count))[case % 6]
                db = [extent, first, first + count, 64, count, roots, count, length]
                for slot in slots:
                    db.extend(slot)
                db.extend(buckets)
                expected = next((i for i, row in enumerate(slots) if row[4] and row[:4] == key), top)
                yield key + db + [top if expected == top else first + expected]


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for vector in vectors():
            print(*vector, sep=",", file=out)
