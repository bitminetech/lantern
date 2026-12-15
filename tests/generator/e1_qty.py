"""Encode scalar boundary and deterministic random cases for the ETHLIB oracle."""
from pathlib import Path
import random
import sys


def values():
    yield from range(256)
    rng = random.Random(0x524c5055)
    for width in range(1, 17):
        hi = 1 << (4 * width)
        lo = hi >> 4
        yield from (lo, lo+1, hi-2, hi-1)
        for _ in range(512):
            yield rng.randrange(lo, hi)


def encode(n):
    return f"{n},{hex(n)}"


if __name__ == "__main__":
    Path(sys.argv[1]).write_text("".join(encode(n) + "\n" for n in values()))
