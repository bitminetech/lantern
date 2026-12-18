"""Ordered SSZ pairs, including zero subtrees, bit flips and swapped siblings."""
import hashlib
from pathlib import Path
import sys


def pairs():
    zero = bytes(32)
    for i in range(41):
        yield zero + zero
        zero = hashlib.sha256(zero + zero).digest()
    for i in range(512):
        yield (1 << i).to_bytes(64, "little")
    yield b"\xff" * 64
    for i in range(43):
        data = hashlib.sha512(b"lantern_sr_hash" + bytes([i])).digest()
        yield data
        yield data[32:] + data[:32]


with Path(sys.argv[1]).open("w", encoding="ascii") as out:
    for pair in pairs():
        print(",".join(map(str, pair + hashlib.sha256(pair).digest())), file=out)
