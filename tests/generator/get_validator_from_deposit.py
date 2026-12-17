"""Deterministic deposit amounts and credential bytes for both balance rules."""
import sys
from pathlib import Path


def amounts():
    for n in (0, 1, 999999999, 1000000000, 1000000001, 31999999999, 32000000000,
              32000000001, 33000000000, 2047999999999, 2048000000000, 2048000000001,
              2**63-1, 2**63, 2**64-2, 2**64-1):
        for prefix in (0, 1, 2, 3, 127, 255):
            yield n, prefix
    for prefix in range(256):
        yield ((prefix + 1) * 0x9e3779b97f4a7c15) % 2**64, prefix


with Path(sys.argv[1]).open("w", encoding="ascii") as out:
    for i, (amount, prefix) in enumerate(amounts()):
        rounded = amount - amount % 1000000000
        standard = min(rounded, 32000000000)
        modern = min(rounded, 2048000000000) if prefix == 2 else standard
        print(amount, prefix, (i * 73) % 256, standard, modern, sep=",", file=out)
