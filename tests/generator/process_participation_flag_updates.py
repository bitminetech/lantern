import sys


def inputs():
    lengths = (0, 1, 7, 8, 9, 15, 16, 17, 63, 256, 1023, 1024)
    for flags in lengths:
        for validators in lengths:
            used = (flags + 7) & ~7
            needed = (validators + 7) & ~7
            for prev in (max(0, used - 8), used, used + 8):
                for curr in (used, max(used, needed), max(used, needed) + 8):
                    yield flags, validators, prev, curr, int(flags > prev or validators > curr)


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii") as output:
        for args in inputs():
            print(*args, sep=",", file=output)
