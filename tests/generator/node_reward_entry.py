"""Exercise every prefix length, duplicate keys, boundary indices and rollback."""
from pathlib import Path
import sys


def cases():
    for n in range(514):
        for index, length in [(n, n+1), (n, n), (0, 0), (n//2, 0), (2**64-1, 514)]:
            found = index if index < n else n
            failed = found == n and index >= length
            yield n, index, length, n % 256, 0, n + (found == n and not failed), 56 if failed else 0, found
    for n in range(1, 514):
        yield n, 0, 0, 255, 1, n, 0, 0


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for row in cases():
            print(*row, sep=",", file=out)
