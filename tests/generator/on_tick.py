"""Clock ticks for both presets. Expected bits name the fields that change."""
import sys

TOP = 2**64 - 1


def expected(g, old, new, d, j, f, uj, uf, width):
    if min(old, new) < g:
        return 4, 0, 0, 0
    a, b = (old-g)//d, (new-g)//d
    boundary = a//width < b//width
    return 0, int(a < b), int(boundary and j < uj), int(boundary and f < uf)


def cases():
    for clock in (
        (9, 8, 9, 1), (9, 9, 8, 1), (TOP, 0, 1, 1), (0, 0, TOP, TOP),
        (0, TOP, 0, 1), (0, TOP-1, TOP, 1), (0, TOP-32, TOP, 1), (0, TOP-128, TOP, 1),
        (1, 1, 1, 12000), (1, 1, 12000, 12000), (1, 1, 12001, 12000),
        (1, 12001, 24000, 12000), (1, 24000, 12001, 12000),
        (TOP-64, TOP-64, TOP, 2), (0, 0, TOP, 2**63), (0, 0, TOP, 2**57),
        *((123, 123+old*12000, 123+new*12000+300, 12000) for old, new in (
            (0,7), (0,8), (7,9), (9,13), (7,31), (8,32), (31,32), (31,33),
            (32,32), (32,33), (32,63), (33,64), (64,32), (16,96), (7,103), (0,128)))
    ):
        for checkpoints in ((0,1,0,0), (0,TOP,1,TOP), (5,1,2,TOP), (2,3,TOP,4)):
            data = clock + checkpoints
            yield (*data, *expected(*data, 32), *expected(*data, 8))


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for row in cases():
            print(*row, sep=",", file=out)
