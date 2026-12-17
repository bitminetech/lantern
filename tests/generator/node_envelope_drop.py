"""Envelope rejection covers old IDs, statuses, lengths and poisoned outputs."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for ident in (0, 1, 2, 2**32, 2**63, 2**64 - 1, *(1 << j for j in range(2, 32))):
            for status in (0, 1, 2, 3, 4, 5, 6, 7, 2**63, 2**64 - 1):
                for length in (0, 1, 8, 4096, 2**64 - 1):
                    for fill in (0, 0xa7, 255):
                        print(ident, status, length, fill, ident if status else 0,
                              0 if status else ident, 7 if status else 0, length, sep=",", file=out)
