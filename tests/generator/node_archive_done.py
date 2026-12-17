"""Archive cursor updates across segment, slot, length and offset boundaries."""
from pathlib import Path
import sys


if __name__ == "__main__":
    end = (1 << 64) - 1
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for slot in (0, 1, 8191, 8192, 8193, 1 << 32, 1 << 63, end):
            for first in (0, 1, slot, slot - 1 if slot else end, 8192, 1 << 63, end):
                for off in (0, 1, 8, 1 << 32, (1 << 44) - 8, (1 << 44) - 1):
                    for length in (*range(17), 31, 32, 33, 255, 1 << 31, (1 << 32) - 1, 1 << 32):
                        print(slot, first, off, length, (slot ^ first ^ length) & 255,
                              slot, min(slot, first), slot // 8192, off + ((length + 87) & ~7),
                              0, sep=",", file=out)
