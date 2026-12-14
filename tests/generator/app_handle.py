"""Exercise the slot/generation boundary and full unsigned input domain."""

from itertools import product
from pathlib import Path
import sys


def main(path: Path) -> None:
    mask = 2**64 - 1
    words = (0, 1, 2, 7, 8, 255, 2**31, 2**32 - 1, 2**32, 2**32 + 1, 2**63, mask)
    with path.open("w", encoding="ascii", newline="") as output:
        for base, offset, generation in product(words, repeat=3):
            handle = ((base + offset) | (generation << 32)) & mask
            print(base, offset, generation, 0, handle, sep=",", file=output)


if __name__ == "__main__":
    main(Path(sys.argv[1]))
