"""Every byte in each position plus all tail sizes and full valid groups."""
from base64 import urlsafe_b64decode
from pathlib import Path
import sys


if __name__ == "__main__":
    alphabet = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for n in range(17408):
            if n < 1024:
                size = 4
                text = bytearray(b"_Az-")
                text[n // 256] = n % 256
                result = sum((alphabet.index(b) if b in alphabet else 2**24) << (18 - 6*i)
                             for i, b in enumerate(text))
            else:
                size = 1 + (n % 4)
                value = n * 0x9e3779
                text = bytes(alphabet[(value >> (i * 6)) % 64] for i in range(size)).ljust(4, b"A")
                result = int.from_bytes(urlsafe_b64decode(text), "big")
            print(int.from_bytes(text, "little"), size, n & 255, result, sep=",", file=out)
