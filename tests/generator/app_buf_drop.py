"""Remove every entry of every nonempty list fitting a 4 KiB page."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for count in range(1, 171):
            for pos in range(count):
                for seed in (0, 1, 2**63, 2**64 - 1):
                    print(pos, count, seed, count - 1, *(
                        seed ^ ((count - 1) * 32 + k) for k in range(3)), sep=",", file=out)
