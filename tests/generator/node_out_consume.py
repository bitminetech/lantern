import sys


def cases():
    for seed in range(8):
        for n in range(33):
            sizes = [8 * (1 + (i + 1) * seed % 8) for i in range(n)]
            for request in (0, 1, n // 2, n, n + 1, 2**64 - 1):
                yield seed, request, sum(sizes), 0, sum(sizes[request:])


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for row in cases():
            print(*row, sep=",", file=out)
