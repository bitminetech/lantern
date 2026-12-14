"""Generate independent gossip-fork and hexadecimal decoding cases."""
from pathlib import Path
import sys


def main(path):
    topics = [*range(256), (1 << 32) + 17, 1 << 63, (1 << 64) - 1]
    with path.open("w", encoding="ascii", newline="") as out:
        for fork in range(8):
            for topic in topics:
                result = 7 if topic == 17 else fork
                print(0, fork, topic, 0, result, sep=",", file=out)
        for byte in range(256):
            digit = b"0123456789abcdef".find(bytes([byte]).lower())
            print(1, byte, 0, 0, digit if digit >= 0 else 16, sep=",", file=out)


if __name__ == "__main__":
    main(Path(sys.argv[1]))
