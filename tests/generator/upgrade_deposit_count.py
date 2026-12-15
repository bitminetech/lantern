"""Electra waiting validators, compounding credentials and excess balances."""
from pathlib import Path
import sys


MAX = (1 << 64) - 1
MIN = 32_000_000_000


def cases():
    for tag in range(256):
        for epoch in (MAX, MAX - 1):
            yield 1, 0, tag, 255 - tag, epoch, MAX
    for n in range(17):
        for k in range(n + 1):
            for tag in (1, 2):
                for amount in (0, MIN - 1, MIN, MIN + 1, MAX):
                    yield n, k, tag, 0xa5, 0, amount


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for n, k, tag, fill, epoch, amount in cases():
            queued = n if epoch == MAX or (tag == 2 and amount > MIN) else k
            print(n, k, tag, fill, epoch, amount, 0, queued, sep=",", file=out)
