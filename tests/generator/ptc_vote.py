"""Generate PTC vote cases for both Gloas presets."""
import csv
import random
import sys


def cases(n):
    rng = random.Random(98534 + n)
    for row in range(256):
        key = [0, 2**64 - 1, 2**63, rng.getrandbits(64)][row // 8 % 4]
        flags = [row >> j & 1 for j in range(3)]
        mode = row // 8
        pivot = [0, 7, 8, n - 1, 63, 64, 255, 256][mode % 8] % n
        committee = []
        before = [rng.randrange(256) if mode >= 4 else (0, 255, 170, 85)[mode]
                  for _ in range(n // 2)]
        after = before.copy()
        count = 0
        for i in range(n):
            hit = (mode == 1 or 2 <= mode < 16 and i == pivot or
                   mode >= 16 and rng.randrange(16) < mode - 15)
            miss = rng.getrandbits(64)
            committee.append(key if hit else miss if miss != key else key ^ 1)
            if hit:
                count += 1
                if flags[2]:
                    for field, value in enumerate([1, flags[0], 1, flags[1]]):
                        index = field * (n // 8) + i // 8
                        mask = 1 << (i % 8)
                        after[index] = (after[index] & ~mask) | (mask * value)
        yield [n, key, *flags, *committee, *before, count, *after]


if __name__ == "__main__":
    with open(sys.argv[1], "w", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        for size in (16, 512):
            writer.writerows(cases(size))
