"""Exercise every input byte and both nibbles across aligned and short spans."""
from pathlib import Path
import random
import sys


def values():
    yield b""
    for b in range(256):
        yield bytes([b])
    rng = random.Random(0xE1)
    for n in range(1, 257):
        yield bytes(n)
        yield bytes([255]) * n
        yield bytes(range(n))
        yield bytes(reversed(range(n)))
        yield (b"\x09\x9a\xaf\xf0" * 64)[:n]
        for _ in range(3):
            yield rng.randbytes(n)


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="\n") as output:
        for value in values():
            print(len(value), *value, *value.hex().encode("ascii"), sep=",", file=output)
