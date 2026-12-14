#!/usr/bin/env python3
"""Check every initial log line length and all 64 one-hot length words."""

from pathlib import Path
import sys

lengths = set(range(513)) | {1 << bit for bit in range(64)} | {(1 << 64) - 1}
with Path(sys.argv[1]).open("w") as stream:
    for length in sorted(lengths):
        print(length, 0, len(b"YYYY-MM-DD HH:MM:SS.mmm LEVEL "), sep=",", file=stream)
