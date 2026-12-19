import sys


def position(current, slot, fork, n):
    now = current // n
    epoch = slot // n
    if epoch < fork or abs(now - epoch) > 1:
        return 999
    return slot + n - now * n


def inputs():
    top = (1 << 64) - 1
    for n in (8, 32):
        for index in range(3 * n):
            yield 5*n + 3, 4*n + index, 4
        for current in (0, n-1, n, top-n, top):
            for slot in (0, 1, n-1, n, 2*n-1, 2*n, top-2*n, top-n, top):
                for fork in (0, slot // n, slot // n + 1, top):
                    yield current, slot, fork


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii") as output:
        for k, args in enumerate(inputs()):
            print(*args, position(*args, 32), position(*args, 8), k % 8, k % 11, sep=",", file=output)
