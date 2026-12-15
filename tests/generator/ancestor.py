"""Fork-choice walks over ordered parents, with pruned edges and slot gaps."""
import random
import sys


def cases():
    rng = random.Random(498381)
    far = 2**64 - 1
    for case in range(512):
        count = (1, 2, 3, 8, 16, 24, rng.randrange(1, 25), 24)[case % 8]
        nodes = []
        slot = (0, 1, 2**63 - 8, far - 16 * count)[(case // 8) % 4]
        for j in range(count):
            slot += rng.randrange(1, 16)
            parent = far if j == 0 else j - 1
            if j and case % 5 in (1, 2):
                parent = far if rng.randrange(5) == 0 else rng.randrange(j)
            nodes.append((slot, parent, rng.randrange(2)))
        i = count - 1 if case % 3 else rng.randrange(count)
        p = rng.randrange(3)
        limit = rng.choice([0, 1, slot, far, nodes[i][0] - 1, nodes[i][0], nodes[0][0],
                            nodes[rng.randrange(count)][0], rng.randrange(far)])
        words = [count, i, p, limit]
        for node in nodes:
            words.extend(node)
        while nodes[i][0] > limit:
            _, i, p = nodes[i]
            if i == far:
                break
        yield words + ([33, 0, 0] if i == far else [0, i, p])


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for vector in cases():
            print(*vector, sep=",", file=out)
