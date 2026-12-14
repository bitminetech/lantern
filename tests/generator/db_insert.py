"""Construct collisions with a known first empty index, including wraparound."""
from pathlib import Path
import sys


if __name__ == "__main__":
    top = (1 << 64) - 1
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for i in range(1280):
            count = 1 << (i % 8)
            roots = 64 + 104 * ((i // 8) % 11)
            key = [0, top, 1 << 63, (i * 0x9E3779B97F4A7C15) & top][(i // 8) % 4]
            value = [top, 1, 1 << 63, i + 1][(i // 32) % 4]
            distance = [0, count - 1, (i // 8) % count, count // 2][(i // 128) % 4]
            print(roots, count, key, value, distance, (key + distance) % count, sep=",", file=out)
