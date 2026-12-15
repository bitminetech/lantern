"""Every path interval and flag, including discarded low bits and empty paths."""
from pathlib import Path
import sys


def keys():
    yield 0
    yield (1 << 64) - 1
    yield 0x0123456789abcdef
    yield 0xfedcba9876543210
    for bit in range(64):
        yield 1 << bit


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for key in keys():
            for start in range(11):
                for end in range(start, 11):
                    path = f"{key:016x}"[start:end]
                    for mode in (0, 2):
                        tag = str(mode+1) if len(path) % 2 else str(mode)+"0"
                        hp = bytes.fromhex(tag + path)
                        rlp = hp if len(hp) == 1 else bytes([128+len(hp)]) + hp
                        print(key, start, end, mode, int.from_bytes(rlp, "big"), len(rlp), sep=",", file=out)
