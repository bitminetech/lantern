"""All byte values at four start offsets and all-whitespace suffixes."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for i in range(1088):
            start = i // 256 if i < 1024 else i % 8
            byte = i % 256
            pos = start + byte % 17 if i < 1024 else start + i - 1024
            end = pos + 2 if i < 1024 else pos
            expected = pos + int(i < 1024 and byte in (9, 10, 13, 32))
            print(start, end, pos, byte, expected, sep=",", file=out)
