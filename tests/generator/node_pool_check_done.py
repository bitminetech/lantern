"""Check stale, accepted and rejected pool completions across u64 boundaries."""
from itertools import product
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        words = (0, 1, 2, 2**63, 2**64 - 1)
        for data, result, topic, state, stored in product(words, repeat=5):
            live = topic != 0 and state == 2 and data == stored
            print(data, result, topic, state, stored, 1 if live and result == 0 else state,
                  int(live and result != 0), sep=",", file=out)
