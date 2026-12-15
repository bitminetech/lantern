import sys


def cases():
    for seed in range(8):
        for n in (*range(29), 31, 64, 511, 2048):
            for request in (0, min(n, 1), n // 2, max(0, n - 1), n, (n + seed) % (n + 1)):
                yield seed, request, n, 0, n - request


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for row in cases():
            print(*row, sep=",", file=out)
