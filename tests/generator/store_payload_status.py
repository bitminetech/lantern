"""All ordered forests on up to three live rows and every status assignment."""
from itertools import product
from pathlib import Path
import sys

NONE = (1 << 64) - 1


def pack(words):
    return sum(v << (8 * i) for i, v in enumerate(words))


def cases():
    for size in range(1, 4):
        for parents in product(*(range(i + 1) for i in range(size))):
            # Parent handle zero is absent, the others are one-based.
            for flags in product(range(3), repeat=size):
                for node, answer in product(range(size), range(2)):
                    final = list(flags)
                    if answer == 0:
                        cursor = node
                        while cursor >= 0 and final[cursor] == 2:
                            final[cursor] = 0
                            cursor = parents[cursor] - 1
                    elif final[node] == 2:
                        final[node] = 1
                        for j in range(node + 1, size):
                            if parents[j] and final[parents[j] - 1] == 1 and final[j] == 2:
                                final[j] = 1
                    yield size, node, answer, pack(parents), pack(flags), 0, pack(final)
    for node in (0, NONE):
        for answer in (0, 1, NONE):
            yield 0, node, answer, 0, 0, 33, 0
    for node in (2, 3, NONE):
        for answer in (2, NONE):
            yield 3, node, answer, 0x020100, 0x020202, 33 if node >= 3 else 0, 0x020202


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for row in cases():
            print(*row, sep=",", file=out)
