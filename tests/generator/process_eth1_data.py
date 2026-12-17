"""Exercise each comparison word, period limits, strict majorities and rollback."""
import sys


def cases(period):
    for i in range(9):
        for seed in (0, 255, 157):
            yield 3, 2, i, seed, 72, 1048576
    half = period // 2
    for n, matches in ((0, 0), (1, 1), (half-1, half-1), (half, half),
                       (half+1, half-1), (half+1, half), (period-1, 0),
                       (period-1, half-1), (period-1, half), (period-1, period-1),
                       (period, period)):
        for room, scratch in ((0, 1048576), (64, 1048576), (72, 1048576),
                              (144, 1048576), (72, 8), (72, 1048568)):
            yield n, matches, n % 9, 37, room, scratch


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for period in (32, 2048):
            for n, matches, word, seed, room, scratch in cases(period):
                fail = n >= period or room < 72 or scratch < 1048576
                print(period, n, matches, word, seed, room, scratch, int(fail),
                      int(not fail and 2 * (matches + 1) > period), sep=",", file=out)
