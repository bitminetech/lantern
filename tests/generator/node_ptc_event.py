"""SSZ width boundaries, every block status and all state ID bits."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for length in (0, 1, 8, 40, 144, 145, 146, 147, 148, 146 + (1 << 32), 1 << 63, (1 << 64) - 1):
            for status in (*range(7), (1 << 32) + 3, (1 << 64) - 1):
                for state in (0, (1 << 64) - 1, *(1 << i for i in range(64))):
                    selected = state if length == 146 and status == 3 else 0
                    print(length, state, status, (length ^ state ^ status) & 255,
                          46 if selected else 0, selected, sep=",", file=out)
