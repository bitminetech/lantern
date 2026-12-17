"""Shell event routing and guarded discv5 queue writes."""
from pathlib import Path
import sys


def rows():
    for kind in (0, 23, 24, 25, 2**64 - 1):
        for socket in (0, 42, 2**64 - 1):
            for size in (*range(17), 23, 24, 63, 64, 127, 255, 512, 1024, 1272,
                         1273, 1279, 1280, 1281, 1288, 1500):
                record = 56 + (size + 7) // 8 * 8
                for used in (0, 16, 136):
                    for free in (0, record - 8, record, record + 8):
                        outcome = int(kind == 24 and socket == 42)
                        if outcome and size <= 1280 and free < record:
                            outcome = 2
                        yield kind, socket, size, used, free, outcome


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for row in rows():
            print(*row, sep=",", file=out)
