"""Both masks at every bit, first peer, overlap and saturated coverage."""
from pathlib import Path
import sys


if __name__ == "__main__":
    full = (1 << 64) - 1
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for i in range(64):
            values = (0, full, 1 << i, full ^ (1 << i), (1 << i) - 1, 0xaaaaaaaaaaaaaaaa)
            for seen in values:
                for custody in values:
                    repeat = seen & custody
                    for short in (0, 1, 255, 1 << 31, 1 << 32, 1 << 63, 1 << i, full):
                        print(seen, custody, short, (seen ^ custody ^ short) & 255,
                              seen | custody, short & ~repeat, sep=",", file=out)
