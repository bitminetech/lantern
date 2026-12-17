"""Remove every position in all small occupancy maps, plus long empty runs."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for count in (*range(1, 9), 40):
            masks = range(1 << count) if count <= 8 else (
                0, 1, 1 << 39, (1 << 40) - 1, 0xaaaaaaaaaa, 0x5555555555)
            for mask in masks:
                for pos in range(count):
                    data = (0, 1, 2**63, 2**64 - 1)[(mask + pos) % 4]
                    new_count = (mask & ~(1 << pos)).bit_length()
                    print(pos, count, mask, data, new_count, sep=",", file=out)
