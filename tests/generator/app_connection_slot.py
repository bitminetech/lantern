"""Connection bounds, generation and active-state vectors for both App tables."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for tag, stride in enumerate((56, 4200)):
            for n in (0, 1, 4):
                for index in (0, 1, 2, 3, 4, (1 << 32) - 1):
                    for generation in (0, 1, (1 << 32) - 1):
                        for state in (0, 1, 1 << 63):
                            for stale in (0, 1):
                                value = index * stride if index < n and state and not stale else (1 << 64) - 1
                                print(tag, n, index | (generation << 32), generation + stale,
                                      state, 0, value, sep=",", file=out)
