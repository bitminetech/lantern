"""Slot-time overflow, early arrivals and conversion to microseconds."""
from pathlib import Path
import sys


if __name__ == "__main__":
    limit = 2**64 - 1
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for slot in (0, 1, 2, 7, 32, 8192, 2**32, limit // 12000, limit // 12000 + 1,
                     limit // 1000, limit // 1000 + 1, 2**63, limit):
            for duration in (0, 1, 12, 999, 1000, 6000, 12000, limit):
                for genesis in (0, 1, 1606824023000, limit):
                    start = genesis + slot * duration
                    for when in (0, max(0, start - 1), start, start + 1, start + limit // 1000,
                                 start + limit // 1000 + 1, limit):
                        now = when & limit
                        delay = min(limit, 1000 * max(0, now - start))
                        for fill in (0, 0xa7, 255):
                            print(slot, duration, now, genesis, fill, delay, sep=",", file=out)
