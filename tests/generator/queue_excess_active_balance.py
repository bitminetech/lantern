"""Exercise balance and room boundaries at different validator positions."""
import sys


def cases():
    for count in (0, 1, 31):
        for pos in (0, 1, 7):
            for room in (0, 184, 192, 200, 384):
                for seed in (0, 255, 0x9d):
                    for bal in (0, 31999999999, 32000000000, 32000000001, 2**63, 2**64-1):
                        yield count, pos, room, seed, bal, int(bal > 32000000000 and room < 192)


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for row in cases():
            print(*row, sep=",", file=out)
