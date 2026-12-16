#!/usr/bin/env python3
# Phase 0 variable-length records, empty lists and capacity boundaries.

from pathlib import Path
import sys

with Path(sys.argv[1]).open("w") as stream:
    for n in range(17):
        for seed in range(8):
            used = sum(176 + 8 * ((seed + i) % 4) for i in range(n))
            for room in (0, max(0, used - 8), used, used + 8, 3240):
                print(n, seed, room, used, int(used > room), sep=",", file=stream)
