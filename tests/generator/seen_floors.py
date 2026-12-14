"""Exercise both slot widths, genesis, zero durations and saturation boundaries."""
from pathlib import Path
import sys


if __name__ == "__main__":
    limit = 2**64 - 1
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for duration in (0, 1, 6, 12000, 2**63, limit):
            for genesis in (0, 1, 300, limit):
                for n in (0, 1, 2, 23, 24, 31, 32, 95, 96, 127, 128, limit):
                    for delta in (-1, 0, 1):
                        now = min(limit, max(0, genesis + n * duration + delta))
                        slot = max(0, now - genesis) // duration if duration else 0
                        for epoch in (0, 1, 2**59 - 1, 2**59, 2**61 - 1, 2**61, limit):
                            answers = []
                            for width in (32, 8):
                                answers.extend((max(0, slot // width - 3), max(0, slot - 1),
                                                min(limit, epoch * width)))
                            print(now, genesis, duration, epoch, *answers, sep=",", file=out)
