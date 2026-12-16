"""Generate action-buffer and DbRecord boundary cases for the append leaf."""
from itertools import product
from pathlib import Path
import sys


def main(path: Path) -> None:
    top = (1 << 64) - 1
    data = (0, 1, 2, 2**32, 2**32 + 1, 2**63, top - 1, top)
    with path.open("w", encoding="ascii", newline="") as output:
        for start, used, extra, side, i, j in product(
                (24, 64), (0, 8, 128, 512), (0, 80), (0, 1), range(8), range(8)):
            extent = start + used + 128 + extra
            length = data[j] % (top - 23)
            root = [(data[i] ^ (0x0102030405060708 * (k + 1))) for k in range(4)]
            header = [1 + side * (1 + j % 2), data[j], i * side, *root, 24 + length, 24, length]
            fields = [data[i], data[j], side, data[(i + j) % 8], *header]
            print(extent, start, used, *fields, 0, used + 128, 128, 9, *fields, sep=",", file=output)


if __name__ == "__main__":
    main(Path(sys.argv[1]))
