"""Rebuild an empty, dirty or stale index, including wrapping collision chains."""
import csv
import random
import struct
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from seen_key import cases, start


def rebuild():
    rng = random.Random(5432)
    for k, row in enumerate(cases(False)):
        keys = row[5:179] if k % 2 == 0 else row[179:]
        before = bytearray(struct.pack("<174Q", *keys))
        before[112:368] = rng.randbytes(256) if k % 3 else b"\xff" * 256
        after = before.copy()
        after[112:368] = bytes(256)
        taken = set()
        for i in range(keys[2]):
            j = start(keys[46+4*i:50+4*i])
            while j in taken:
                j = (j + 1) % 64
            taken.add(j)
            struct.pack_into("<I", after, 112 + 4*j, i + 1)
        yield struct.unpack("<348Q", before + after)


if __name__ == "__main__":
    with open(sys.argv[1], "w", newline="") as stream:
        csv.writer(stream, lineterminator="\n").writerows(rebuild())
