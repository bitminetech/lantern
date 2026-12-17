"""Cases at both payment boundaries, with and without queue space."""
from pathlib import Path
import sys

with Path(sys.argv[1]).open("w", encoding="ascii") as out:
    for limit in (16, 64):
        for i in (0, limit//2-1, limit//2, limit-1, limit, 2**64-1):
            for amount in (0, 1, 2**63, 2**64-1):
                for count in (0, 3):
                    for room in (0, 32, 40):
                        status = 70 if i >= limit else int(amount > 0 and room < 40)
                        print(limit, i, amount, count, room, status, sep=",", file=out)
