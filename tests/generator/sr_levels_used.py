#!/usr/bin/env python3
"""Exercise all 64 one-hot words and small initial output values."""

from pathlib import Path
import sys

remaining, levels = 46, 0
while remaining > 0:
    remaining -= 4**levels
    levels += 1

values = set(range(513)) | {1 << bit for bit in range(64)} | {(1 << 64) - 1}
with Path(sys.argv[1]).open("w") as stream:
    for value in sorted(values):
        print(value, 0, levels, sep=",", file=stream)
