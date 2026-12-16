"""Column shape boundaries and schedules with exact epoch transitions."""
import sys


def cases():
    top = 2**64 - 1
    lengths = [(0, 0, 0), (0, 1, 1), (1, 0, 0), (1, 1, 1), (1, 1, 2), (2, 1, 2),
               (2, 2, 1), (2, 2, 2), (3, 3, 3), (4, 4, 4), (5, 5, 5),
               (34, 34, 34), (35, 35, 35), (4096, 4096, 4096)]
    for i in (0, 127, 128, top):
        for cells, count, proofs in lengths:
            valid = int(i < 128 and cells == count == proofs and count > 0)
            for schedule in (0, 2, 32):
                for slot in (0, 15, 16, 23, 24, 63, 64, 95, 96, top):
                    def fulu(slots):
                        # Entries start at epochs 2, 3, ..., schedule + 1.
                        active = min(schedule, max(0, slot // slots - 1))
                        return int(valid and count <= 2 + active)

                    yield i, cells, count, proofs, slot, schedule, fulu(32), fulu(8), valid


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for row in cases():
            print(*row, sep=",", file=out)
