"""Compare full and partial words on both sides of the base boundary."""
from pathlib import Path
import sys


def vectors():
    for word in (0, 1, 3, 7):
        start = 8 * word
        for tail in (1, 2, 3, 4, 5, 6, 7, 8, 9, 16):
            size = start + tail
            for common in sorted({0, max(start-1, 0), *range(start, size+1)}):
                for mutation in range(10):
                    base = bytes((i * 239 + 131) % 256 for i in range(common))
                    state = bytearray(base.ljust(size, b"\0"))
                    if mutation < 8 and start + mutation < size:
                        state[start+mutation] ^= 0xff
                    if mutation == 9:
                        state[:] = b"\0" * size
                    def read(data):
                        return int.from_bytes(data[start:start+8], "little")
                    yield common, size, word, mutation, 0, int(read(base) != read(state))


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for row in vectors():
            print(*row, sep=",", file=out)
