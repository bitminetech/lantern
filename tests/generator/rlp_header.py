"""Both RLP payload kinds, short forms, all byte-width transitions and uint64 limits."""
from pathlib import Path
import sys


def lengths():
    yield from range(256)
    for width in range(1, 9):
        yield from range(256**width - 16, min(256**width + 16, 2**64))
        for byte in range(1, 256):
            yield (byte << (8*(width-1))) | (0x0123456789abcdef % 256**(width-1))


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for base in (128, 192):
            for length in lengths():
                data = b"" if length < 56 else length.to_bytes((length.bit_length()+7)//8, "big")
                tag = base + (length if length < 56 else 55 + len(data))
                print(length, base, tag, len(data), int.from_bytes(data, "little"), sep=",", file=out)
