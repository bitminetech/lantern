"""Both topic directions, every subnet bit, overlaps and the absent next digest."""
from pathlib import Path
import sys


if __name__ == "__main__":
    full = (1 << 64) - 1
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for i in range(64):
            values = (0, full, 1 << i, full ^ (1 << i), (1 << i) - 1, 0xaaaaaaaaaaaaaaaa)
            for include in values:
                for exclude in values:
                    mask = include & ~exclude
                    for digest in (0, 1, 255, 1 << 31, 1 << 32, 1 << 63, 1 << i, full):
                        print(include, exclude, digest, (include ^ exclude ^ digest) & 255,
                              mask, mask if digest else 0, sep=",", file=out)
