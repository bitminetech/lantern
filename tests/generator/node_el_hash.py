"""Test both cached hash fields, ambiguous selectors, and packed word boundaries."""
import random
import sys


def cases():
    rng = random.Random(19211)
    for era in [*range(10), 2**63, 2**64-1]:
        for full in [0, 1, 2, 2**63, 2**64-1]:
            for i in range(5):
                node = [rng.getrandbits(64) for _ in range(32)]
                if i < 4:
                    node[22+i] = 0
                    node[28+i] = 2**64-1
                field = 28 if era == 7 and full == 0 else 22
                yield era, full, *node, *node[field:field+4]


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for case in cases():
            print(*case, file=out, sep=",")
