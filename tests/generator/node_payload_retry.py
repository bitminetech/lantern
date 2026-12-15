"""Test block priority, retry slot wraparound, and unchanged block words."""
import random
import sys


def cases():
    rng = random.Random(9912)
    top = 2**64 - 1
    for block in (0, 7, 8, 9, top):
        for envelope in (0, 3, 4, 5, 2**63, top):
            for slot in (0, 1, 2**63-1, 2**63, top-1, top, *(rng.getrandbits(64) for _ in range(4))):
                row = [rng.getrandbits(64) for _ in range(31)]
                row[11], row[28] = block, envelope
                result = row.copy()
                if block == 8:
                    result[11] = 7
                elif envelope == 4:
                    result[28] = 3
                if block == 8 or envelope == 4:
                    result[16] = (slot + 1) & top
                yield slot, *row, *result


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for case in cases():
            print(*case, file=out, sep=",")
