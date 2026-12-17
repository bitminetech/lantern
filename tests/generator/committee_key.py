#!/usr/bin/env python3
"""Decision roots at epoch, circular history and uint64 boundaries."""
from pathlib import Path
import sys


def rows():
    limit = 1 << 64
    for minimal, slots, span in ((0, 32, 8192), (1, 8, 64)):
        for epoch in (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 35,
                      span // slots + 3, span // slots + 4, span // slots + 5,
                      2 * span // slots + 5, limit // slots - 1, limit // slots,
                      limit // slots + 3, limit // slots + 4, limit // slots + 5,
                      limit // slots + 6, limit - 2, limit - 1):
            target = 0 if epoch < 5 else (epoch - 4) * slots - 1
            for current in (0, 1, slots, slots + 1, max(target - 1, 0), target, target + 1,
                            target + 2, target + span - 1, target + span, target + span + 1,
                            span, span + 1, limit - 2, limit - 1):
                current %= limit
                hit = target < current <= target + span
                yield minimal, epoch, current, int(hit), 0, 184 + 32 * (target % span) if hit else 0


if __name__ == "__main__":
    Path(sys.argv[1]).write_text("".join(",".join(map(str, row)) + "\n" for row in rows()))
