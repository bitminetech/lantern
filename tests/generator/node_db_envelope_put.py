"""Every one-bit parent hash mismatch, plus matching and status boundaries."""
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
            for status in (0, 1, 4, 5, 6, 7, 1 << 63, limit):
                for fill in (0, 0xa7, 255):
                    kind = 6 if status == 6 and h == parent else 0
                    print(*h, status, h[0], limit-bit, bit, *parent, fill, kind, sep=",", file=out)
