"""Unsigned bid comparison across limb, rounding and saturation boundaries."""
from pathlib import Path
import random
import sys


def words(n):
    return [(n >> (i * 64)) & ((1 << 64) - 1) for i in range(4)]


if __name__ == "__main__":
    rng = random.Random(0x100B1D)
    top = (1 << 256) - 1
    limits = [0, 1, 99, 100, 101, 199, 200, top - 1, top]
    for i in range(32, 256, 32):
        limits.extend([(1 << i) + d for d in (-1, 0, 1)])
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for i in range(16384):
            bid = limits[i % len(limits)] if i < 4096 else rng.getrandbits(256)
            boost = (0, 1, 50, 99, 100, 101, 1 << 63, (1 << 64) - 1, rng.getrandbits(64))[(i // 5) % 9]
            threshold = min(top, (bid // 100) * boost)
            engine = (0, top, rng.getrandbits(256), max(0, threshold - 1), threshold,
                      min(top, threshold + 1), rng.choice(limits))[i % 7]
            print(*words(bid), *words(engine), boost, i & 255, int(engine < threshold), sep=",", file=out)
