"""Encode scalar boundary and deterministic random cases for the ETHLIB oracle."""
from pathlib import Path
import random
import sys


def values():
    yield from range(256)
    rng = random.Random(0x524c5055)
    for width in range(1, 33):
        hi = 1 << (8 * width)
        lo = 128 if width == 1 else hi >> 8
        yield from (lo, lo+1, hi-2, hi-1)
        for _ in range(160):
            yield rng.randrange(lo, hi)


def encode(n):
    data = n.to_bytes((n.bit_length()+7)//8, "big") if n >= 128 else b""
    tag = n if 0 < n < 128 else 128 + len(data)
    fields = [*n.to_bytes(32, "little"), tag, *data]
    return ",".join(map(str, fields))


if __name__ == "__main__":
    Path(sys.argv[1]).write_text("".join(encode(n) + "\n" for n in values()))
