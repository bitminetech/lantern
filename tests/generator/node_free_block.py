"""Block release covers absent and high IDs, old states and poisoned outputs."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for ident in (0, 1, 2, 2**32, 2**63, 2**64 - 1, *(1 << j for j in range(2, 32))):
            for status in (0, 1, 2, 3, 4, 2**64 - 1):
                for state in (0, 1, 8, 4096, 2**64 - 1):
                    for fill in (0, 0xa7, 255):
                        print(ident, status, state, fill, ident, 2**64 - 1, 0, 9, sep=",", file=out)
