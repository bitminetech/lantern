#!/usr/bin/env python3
from pathlib import Path
import sys

with Path(sys.argv[1]).open("w") as stream:
    for limit in (16, 4):
        for count in range(limit + 1):
            for seed in range(8):
                used = count * 48
                for room in (0, max(0, used - 8), used, used + 8, 776):
                    print(limit, count, seed, room, int(used > room), sep=",", file=stream)
