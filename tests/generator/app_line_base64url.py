"""All byte values and sextet boundaries, with one-, two- and three-byte groups."""
from base64 import urlsafe_b64encode
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for size, count in ((1, 256), (2, 8192), (3, 16384)):
            for n in range(count):
                value = (n * 0x9e3779) % (1 << (8 * size))
                raw = value.to_bytes(size, "big").ljust(3, b"\x00")
                encoded = urlsafe_b64encode(raw)
                print(int.from_bytes(raw, "big"), size, n & 255, int.from_bytes(encoded, "little"),
                      sep=",", file=out)
