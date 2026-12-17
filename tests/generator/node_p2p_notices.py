"""All driver kinds, wide unknown tags and all wakeup bits."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for kind in (*range(25), (1 << 32) + 6, (1 << 63) + 7, (1 << 64) - 1):
            for time in (0, (1 << 64) - 1, *(1 << i for i in range(64))):
                for previous in (0, 1, (1 << 63) - 1, 1 << 63, (1 << 64) - 1, time):
                    print(kind, time, previous, (kind ^ time ^ previous) & 255,
                          int(7 <= kind < 23), time if kind == 6 else previous, sep=",", file=out)
