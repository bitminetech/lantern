"""Category matches, differing lengths, zero padding and every individual key bit."""
from pathlib import Path
import random
import struct
import sys


if __name__ == "__main__":
    rng = random.Random(391)
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for n in range(16448):
            length = n % 25
            query = struct.pack("<Q24s", length, rng.randbytes(length))
            candidate = bytearray(query)
            if n % 2:
                bit = (n // 2) % 256
                candidate[bit // 8] ^= 1 << (bit % 8)
            mask = [0, 1, 2**64 - 1, rng.getrandbits(64)][(n // 512) % 4]
            print(*struct.unpack("<4Q", query), *struct.unpack("<4Q", candidate), mask, n % 256,
                  mask if query == candidate else 0, sep=",", file=out)
