"""Complete queue prefixes with fixed and varying aligned event sizes."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for seed in range(16):
            size = 0
            for n in range(33):
                print(seed, n, size, 0, n, sep=",", file=out)
                size += 8 * (1 + (seed + n * seed) % 8)
