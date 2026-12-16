"""Checkpoint epochs around both overflow boundaries, pruned edges and slot gaps."""
import random
import sys


def cases():
    rng = random.Random(392448)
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
        epoch = rng.choice([0, 1, far, nodes[i][0] // 8, nodes[i][0] // 32,
                            2**59-1, 2**59, 2**61-1, 2**61, rng.randrange(far)])
        words = [count, i, 2, epoch]
        for node in nodes:
            words.extend(node)
        for slots in (32, 8):
            limit = epoch * slots
            if limit > far:
                words.extend([4, 0, 0])
                continue
            j, p = i, 2
            while nodes[j][0] > limit:
                _, j, p = nodes[j]
                if j == far:
                    break
            words.extend([33, 0, 0] if j == far else [0, j, p])
        yield words


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for vector in cases():
            print(*vector, sep=",", file=out)
