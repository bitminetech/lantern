"""Exercise both sources and the largest offsets that fit a word."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for response in (0, 1, 2, 3, 255, 2**32, 2**64 - 1):
            for inline in (0, 64, 2**63, 2**64 - 1):
                for first in (0, 8, 2**32, 2**64 - 1):
                    for stride in (0, 1, 8, 4160, 2**62, 2**64 - 1):
                        result = inline if response == 0 else first + (response - 1) * stride
                        if result < 2**64:
                            print(response, inline, first, stride, 0, result, sep=",", file=out)
