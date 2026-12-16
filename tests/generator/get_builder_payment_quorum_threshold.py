"""Gloas quorum boundaries, active/inactive validators and scratch precedence."""
import sys


def cases():
    top = 2**64 - 1
    inputs = [(0, 0, 0, 0), (1, 999_999_999, 0, 0), (1, 1_000_000_000, 0, 1),
              (2, 1_999_999_999, 1, 2), (2, 12_345_678_999, 3_000_000_001, 3),
              (2, top - 1, 1, 2), (2, top, 1, 2), (2, top, top, 3)]
    for offset in (0, 7, 8, 9, 15, 16, 31, 32, 33, 39, 40, 41, 63, 64, 159, 160):
        inputs.append((1, 32_000_000_000 + offset, 0, 3))
        inputs.append((2, top - offset, offset, 1))
    for count, first, second, epoch in inputs:
        limit = 32 + 8 * count
        for room in (8, limit - 1, limit, 80):
            total = first + (second if epoch == 2 else 0)
            status = 1 if room < limit else 4 if total > top else 0
            def quorum(slots):
                return 0 if status else max(total, 10**9) // slots * 6 // 10
            yield count, first, second, epoch, room, status, quorum(32), quorum(8)


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for row in cases():
            print(*row, sep=",", file=out)
