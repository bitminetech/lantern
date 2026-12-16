"""Root lookup, slot gaps, missing parents and overflow before any lookup."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from checkpoint_block import cases


def vectors():
    for words in cases():
        words[2] = 32
        yield words
    for flip in range(33):
        # For the matching key, only the minimal preset walks two edges.
        ends = [33, 0, 0, 33, 0, 0] if flip < 32 else [0, 2, 2, 0, 0, 0]
        yield [3, 2, flip, 1, 8, 2**64 - 1, 1, 9, 0, 0, 32, 1, 1] + ends
    # Empty table, including simultaneous unknown root and epoch overflow.
    yield [0, 0, 32, 0, 33, 0, 0, 33, 0, 0]
    yield [0, 0, 32, 2**59, 4, 0, 0, 33, 0, 0]
    yield [0, 0, 32, 2**61, 4, 0, 0, 4, 0, 0]


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for vector in vectors():
            print(*vector, sep=",", file=out)
