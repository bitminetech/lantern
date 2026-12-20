#!/usr/bin/env python3
"""Cached Gloas proposer boost boundary cases. Emit the same logical rows for both presets."""
import random
import sys

MAX = (1 << 64) - 1


def outcome(threshold, score, parent, nodes, members):
    for balance, flags in members:
        if flags & 18 == 18:
            if not flags & 4:
                return 31, 0
            score += balance
            if score > MAX:
                return 4, 0
    early = any(i != parent and time & 2 and (slot, author) == nodes[parent][:2]
                for i, (slot, author, time) in enumerate(nodes))
    return 0, int(score >= threshold or not early)


def cases():
    randoms = random.Random(7732)
    edge = [0, 1, 2, 7, 32_000_000_000, 1 << 63, MAX - 1, MAX]
    for i in range(1024):
        n = 1 + i % 3
        parent = (i // 3) % n
        k = (i // 9) % 5
        slot = randoms.choice(edge)
        author = randoms.choice(edge)
        nodes = [(slot ^ int(j != parent and i & 8 != 0),
                  author ^ int(j != parent and i & 16 != 0),
                  randoms.choice([0, 1, 2, 3, MAX])) for j in range(n)]
        score = randoms.choice(edge)
        threshold = randoms.choice(edge + [score, min(MAX, score+1)])
        members = [(randoms.choice(edge), randoms.choice([i % 32, 18, 22, MAX, randoms.getrandbits(64)]))
                   for _ in range(k)]
        if i < 128:
            n, parent, k = 3, 1, 2
            nodes = [(slot, author, 1), (slot, author, 2), (slot, author, 2)]
            score, threshold = [(0, 2), (0, 1), (MAX, MAX), (MAX - 1, MAX)][i // 32]
            members = [(0, 22), (1, i % 32)]
        status, value = outcome(threshold, score, parent, nodes, members)
        yield [threshold, score, n, parent, k, status, value,
               *(x for row in nodes + [(0, 0, 0)] * (3 - n) for x in row),
               *(x for row in members + [(0, 0)] * (4 - k) for x in row)]


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="\n") as output:
        for case in cases():
            print(*case, sep=",", file=output)
