"""Exercise every short-key rotation and the RLP width boundaries."""
from pathlib import Path
import sys


def cases():
    for span in range(1, 129):
        for pos in range(span):
            yield pos, span
    for boundary in (128, 256, 65536, 16777216, 2**32):
        for pos in range(max(128, boundary-32), min(boundary+32, 2**32)):
            yield pos, 128
    for width in (1, 2, 3, 4):
        for high in range(1, 256):
            yield (high << (8*(width-1))) | (0xabcdef % 256**(width-1)), 128


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for pos, span in cases():
            i = (pos+1) % span if pos < span else pos
            raw = i.to_bytes((i.bit_length()+7)//8, "big")
            rlp = raw if 0 < i < 128 else bytes([128+len(raw)]) + raw
            key = int.from_bytes(rlp.ljust(8, b"\0"), "big")
            print(pos, span, key, 2*len(rlp), i, sep=",", file=out)
