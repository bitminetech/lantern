"""Partial and complete database words for signed 64-bit counts."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for seed in range(64):
            data = bytes((seed * 131 + i * 239) % 256 for i in range(8))
            for count in [*range(10), 128, 2**63 - 1, 2**63, 2**63 + 1, 2**64 - 8, 2**64 - 1]:
                size = min(count, 8) if count < 2**63 else 0
                print(seed, count, size, 0, int.from_bytes(data[:size], "little"), sep=",", file=out)
