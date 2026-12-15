"""Membership vectors for the two attesting-index lists of a draft record."""
import random
import sys


def cases():
    rng = random.Random(29853)
    for i in range(512):
        q = (0, 1, 2**32 - 1, 2**32, 2**63, 2**64 - 1, rng.getrandbits(64))[i % 7]
        lists = []
        for j in range(2):
            n = (0, 1, 2, 8, 23, rng.randrange(1, 25))[(i // (5 if j else 1)) % 6]
            xs = [q ^ (rng.getrandbits(64) or 1) for _ in range(n)]
            if n and (i // 7) & (1 << j):
                xs[(0, n-1, n // 2)[i % 3]] = q
                if i % 11 == 0:
                    xs[0] = q
            if i % 4 == 0:
                xs.sort()
            lists.append(xs)
        left, right = lists
        yield [q, len(left), len(right), *left, *right, int(q in left and q in right)]


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for vector in cases():
            print(*vector, sep=",", file=out)
