"""Draft clashes, SSZ boundaries and malformed framing for the attester slashing scan."""
import random
import sys


def cases():
    rng = random.Random(0xAC73)
    for i in range(1024):
        variant = 0 if i < 832 else 1 + i % 8
        q = (0, 1, 2**32-1, 2**32, 2**63, 2**64-1, rng.getrandbits(64))[i % 7]
        common = [q] if i % 5 else []
        if i % 4 == 0:
            common.extend(rng.getrandbits(64) for _ in range(3))
        xs = sorted(set(common + [rng.getrandbits(64) for _ in range(i % 17)]))
        ys = sorted(set(common + [rng.getrandbits(64) for _ in range((i // 7) % 20)]))
        rs = [(8, rng.randrange(48), q) for _ in range(i % 5)]
        for x in common:
            if i % 3 == 0 or (i % 3 == 1 and x == q):
                rs.append((5, 416, x))
        if i % 6:
            rs.append((5, 416, q ^ 1))
        rng.shuffle(rs)
        unavailable = {x for k, _, x in rs if k == 5}
        decision = int(not variant and bool((set(xs) & set(ys)) - unavailable))
        yield [variant, len(xs), len(ys), len(rs), *xs, *ys,
               *(v for r in rs for v in r), decision]


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for vector in cases():
            print(*vector, sep=",", file=out)
