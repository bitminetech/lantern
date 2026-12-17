"""Action room across the exact-fit, flush, oversize and uint64 boundaries."""
from pathlib import Path
import sys


if __name__ == "__main__":
    limit = 2**64 - 1
    sizes = (0, 1, 8, 16, 24, 32, 48, 64, 120, 128, 4096, 65536, 2**32, 2**63, limit-1, limit)
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for cap in sizes:
            for request in sizes:
                left = (cap - request) & limit
                for used in (0, 1, max(0, left-1), left, (left+1) & limit, cap, 2**63, limit):
                    offset = used if used <= left else 0
                    for fill in (0, 0xa7, 255):
                        print(cap, used, request, fill, int(request > cap), offset, sep=",", file=out)
