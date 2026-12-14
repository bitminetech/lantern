"""Aligned attestation layouts at capacity boundaries for both presets."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for seed in range(16):
            size = 0
            for count in range(33):
                for cap in (0, max(0, size - 1), size, size + 1, 2**64 - 1):
                    print(seed, count, size, cap, int(cap < size), sep=",", file=out)
                size += 8 * (1 + (count + 1) * seed % 8)
