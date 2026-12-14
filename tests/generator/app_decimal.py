"""All single bytes, decimal boundaries, invalid positions and long zero prefixes."""
from pathlib import Path
import sys


def cases():
    yield b""
    for b in range(256):
        yield bytes([b])
    for length in range(2, 65):
        yield b"0" * length
        yield b"9" * length
        yield b"1234567890" * (length // 10) + b"1234567890"[:length % 10]
    for i in range(20):
        for b in (0, 32, 43, 45, 47, 58, 255):
            yield b"0" * i + bytes([b]) + b"1" * (19-i)
    for n in (10, 255, 65535, 2**32, 2**63, 2**64, 10**20):
        for delta in range(-4, 5):
            for zeros in (0, 64):
                yield b"0" * zeros + str(n + delta).encode("ascii")


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for text in cases():
            n = int(text) if text.isdigit() else 2**64
            print(0 if n < 2**64 else 61, n if n < 2**64 else 0, len(text), *text, sep=",", file=out)
