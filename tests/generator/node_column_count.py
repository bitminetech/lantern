"""Exercise every set bit, clear bit, prefix width and both alternating masks."""
from pathlib import Path
import sys


def masks():
    full = (1 << 128) - 1
    for i in range(128):
        bit = 1 << i
        yield bit
        yield full ^ bit
        yield bit - 1
    yield full
    yield full // 3
    yield full // 3 * 2
    yield 0xF00DBA5E1234567898765432DEADBEEF


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for mask in masks():
            print(mask % (1 << 64), mask >> 64, 0, mask.bit_count(), sep=",", file=out)
