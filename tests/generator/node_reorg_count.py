"""Every one-bit root mismatch, equal roots and counter wraparound."""
from pathlib import Path
import sys


if __name__ == "__main__":
    limit = 2**64 - 1
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for bit in range(257):
            h = [((bit + 7*i) * 0x9e3779b97f4a7c15) & limit for i in range(4)]
            parent = list(h)
            if bit < 256:
                parent[bit // 64] ^= 1 << (bit % 64)
            for count in (0, 1, 2, (1 << 32) - 1, (1 << 63) - 1, 1 << 63, limit - 1, limit):
                for fill in (0, 0xa7, 255):
                    result = (count + (h != parent)) & limit
                    print(*h, *parent, count, fill, result, sep=",", file=out)
