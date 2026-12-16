"""Ancestor walks, overflow boundaries and one differing bit in each of the 32 root bytes."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from checkpoint_block import cases


def vectors():
    for k, words in enumerate(cases()):
        # 32 selects an exact match. Otherwise flip bit 7 of the selected byte.
        words[2] = 32 if k % 3 == 0 else k % 32
        yield words
    for flip in range(33):
        # Slot 32 is an exact hit on mainnet and follows two edges on minimal.
        yield [3, 2, flip, 1, 8, 2**64 - 1, 1, 9, 0, 0, 32, 1, 1, 0, 2, 2, 0, 0, 0]


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for vector in vectors():
            print(*vector, sep=",", file=out)
