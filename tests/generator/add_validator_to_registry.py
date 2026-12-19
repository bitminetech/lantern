"""Registry growth with exact fits, slack, and individually exhausted parts."""
import sys
from pathlib import Path

with Path(sys.argv[1]).open("w", encoding="ascii") as out:
    for i in range(128):
        mode = i % 8
        n = (0, 8, 16, 24)[i//8 % 4] if mode in range(1, 6) else (0, 1, 7, 8, 9, 15, 16, 31)[i//8 % 8]
        amount = (0, 1, 999999999, 1000000000, 31999999999, 32000000000, 32000000001,
                  33000000000, 2047999999999, 2048000000000, 2048000000001, 2**63-1,
                  2**63, 2**64-2, 2**64-1, 17)[i//8]
        tag = (0, 1, 2, 255)[(i+i//8) % 4]
        rounded = amount - amount % 1000000000
        standard = min(rounded, 32000000000)
        modern = min(rounded, 2048000000000) if tag == 2 else standard
        print(n, mode, amount, tag, (i*73) % 256, standard, modern, sep=",", file=out)
