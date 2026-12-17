"""Check every SSZ column, both word boundaries and invalid u64 indices."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        full = 2**128 - 1
        for index in (*range(130), 255, 256, 2**32, 2**63, 2**64 - 1):
            bit = 1 << (index % 128)
            for mask in (0, full, bit, full ^ bit, 1 << ((index + 64) % 128),
                         1 << ((index + 1) % 128), full // 3, 2 * (full // 3)):
                for fill in (0, 0xa7, 255):
                    print(mask % 2**64, mask >> 64, index, fill,
                          (mask >> index) & 1 if index < 128 else 0, sep=",", file=out)
