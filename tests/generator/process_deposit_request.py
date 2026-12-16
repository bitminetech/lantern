"""Exercise aligned tails around the boundary of a complete pending deposit."""
import sys


def cases():
    for count in (0, 1, 2, 7, 31):
        for pad in (0, 8, 248):
            for room in (0, 8, 176, 184, 192, 200, 376, 384):
                for seed in (0, 1, 255, 0x9d):
                    for unset in (0, 1):
                        yield count, pad, room, seed, unset, int(room < 192)


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for row in cases():
            print(*row, sep=",", file=out)
