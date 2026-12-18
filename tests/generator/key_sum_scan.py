"""Flip every individual key bit in both directions for every cache status."""
from pathlib import Path
import sys


if __name__ == "__main__":
    mask = (1 << 64) - 1
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for seed in (0, mask, 0x55aa55aa55aa55aa, 0xaa55aa55aa55aa55):
            key = [(seed ^ (n * 0x9e3779b97f4a7c15)) & mask for n in range(6)]
            for bit in range(385):
                cached = key.copy()
                if bit < 384:
                    cached[bit // 64] ^= 1 << (bit % 64)
                for tag in (0, 1, 2, 3, 255, 1 << 32, 1 << 63, mask):
                    print(*key, tag, *cached, (seed ^ bit ^ tag) & 255,
                          tag if key == cached else 0, sep=",", file=out)
