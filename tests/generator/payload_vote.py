"""ETHLIB PTC thresholds, missing votes, bit order and ignored votes."""
from pathlib import Path
from random import Random
import sys


def queries():
    rng = Random(0x7732)
    for n in (16, 512):
        mask = (1 << n)-1
        for verified in (0, 1):
            for side in (0, 1):
                for k in (0, 1, n//2-1, n//2, n//2+1, n-1, n):
                    for _ in range(32):
                        positives = sum(1 << i for i in rng.sample(range(n), k))
                        present = positives | rng.getrandbits(n)
                        values = (positives | (rng.getrandbits(n) & ~present)) ^ (0 if side else mask)
                        yield n, verified, side, present, values
                for _ in range(256):
                    yield n, verified, side, rng.getrandbits(n), rng.getrandbits(n)


def row(n, verified, side, present, values):
    top = (1 << 64)-1
    fields = [top//3, top//5, top//17, top//257, 0 if side else top, verified, n//2]
    for i in range(8):
        fields.extend([(present >> (64*i)) & top, (values >> (64*i)) & top])
    wins = (present & (values if side else ~values)).bit_count() > n//2
    return *fields, int(wins if verified else not side)


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for q in queries():
            print(*row(*q), sep=",", file=out)
