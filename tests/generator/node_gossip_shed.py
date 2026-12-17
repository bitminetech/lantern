"""Both proposer records, including pending uses, rollover and high-bit IDs."""
from pathlib import Path
import sys


if __name__ == "__main__":
    high = 1 << 63
    limit = (1 << 64) - 1
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for now in (0, 1, 2, 3, 128, high - 1, high, high + 1, limit - 1, limit):
            slots = (0, 1, (now - 3) & limit, (now - 2) & limit, (now - 1) & limit, now, limit - 1, limit)
            for s in slots:
                for t in slots:
                    for u in (0, 1, high, limit):
                        for v in (0, 1, high, limit):
                            for a, b in ((0, 0), (1, limit), (high, 0), (0, high), (limit, high + 1)):
                                print(now, s, u, a, t, v, b, (now ^ s ^ t ^ a ^ b) & 255,
                                      a if u == 0 and s + 2 <= now else 0,
                                      b if v == 0 and t + 2 <= now else 0, sep=",", file=out)
