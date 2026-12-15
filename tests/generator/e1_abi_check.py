"""DepositEvent ABI cases including every single-bit change."""
from pathlib import Path
import random
import sys


def cases():
    fields = [(160, 48), (256, 32), (320, 8), (384, 96), (512, 8)]
    raw = bytearray(576)
    variable = set()
    rng = random.Random(0xe1ab1)
    for i, (offset, size) in enumerate(fields):
        raw[32*i:32*i+32] = offset.to_bytes(32, "big")
        raw[offset:offset+32] = size.to_bytes(32, "big")
        variable.update(range(offset+32, offset+32+size))
    for _ in range(64):
        yield 1, raw
        for j in sorted(variable):
            raw[j] = rng.randrange(256)
    for j in range(len(raw)):
        for bit in range(8):
            raw[j] ^= 1 << bit
            yield int(j in variable), raw
            raw[j] ^= 1 << bit


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", newline="\n") as out:
        for flag, data in cases():
            out.write(str(flag) + "," + ",".join(map(str, data)) + "\n")
