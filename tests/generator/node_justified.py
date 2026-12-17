"""Pending work, all individual node flag bits and arbitrary checkpoint IDs."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for flags in (0, (1 << 64) - 1, *(1 << i for i in range(64)), *(2 | (1 << i) for i in range(32))):
            for state in (0, (1 << 64) - 1, *(1 << i for i in range(64))):
                submit = not flags & 2 and state != 0
                print(flags, state, (flags ^ state) & 255, flags | 2 if submit else flags,
                      state if submit else 0, sep=",", file=out)
