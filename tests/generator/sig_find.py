#!/usr/bin/env python3
"""First-hit precedence, opaque entry headers and every bit of a two-key check."""
from pathlib import Path
import sys


def rows():
    miss = (1 << 64) - 1
    for keys in range(5):
        for count in range(9):
            for first in range(count+1):
                for fault in (0, 1023, 1024+384*keys-1, 2560, 2561, 2562):
                    yield keys, count, first, fault, 0, first % 2 if first < count else miss
    for bit in range(1792):
        yield 2, 2, 1, bit, 0, 1


if __name__ == "__main__":
    Path(sys.argv[1]).write_text("".join(",".join(map(str, row)) + "\n" for row in rows()))
