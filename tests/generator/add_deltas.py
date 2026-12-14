"""All first-overflow positions, exact u64 limits, and full successful lists."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for count in range(25):
            for mode in range(4):
                for failure in range(count + 5):
                    print(count, mode, failure, 4 if failure < count else 0, sep=",", file=out)
