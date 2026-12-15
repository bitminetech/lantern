"""Decoded record boundaries, binary keys and both RLP kinds."""
import sys


def cases():
    for length in range(9):
        for count in (0, 1, 2, 7, 32, 128):
            for pos in (0, count // 2, max(0, count - 1), count):
                for variant in range(5):
                    kind = 2 if variant == 1 else 1
                    value_len = [0, 1, 2, 4, 8][variant]
                    bad = length and variant >= 2
                    hit = pos < count and kind == 1 and not bad
                    yield count, pos, length, variant, kind, value_len, (300 - value_len + (value_len << 32)) if hit else 0


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for row in cases():
            print(*row, sep=",", file=out)
