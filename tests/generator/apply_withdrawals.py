"""Drive the two registries, repeat targets, saturate, and fail after valid rows."""
import sys

FLAG = 1 << 40
MAX = (1 << 64) - 1


def cases(limit, gloas):
    for n in range(limit + 1):
        for seed in range(12):
            ids = [0, 1, 0, 1, FLAG, FLAG + 1, FLAG, 0] if gloas else [0, 1, 0, 0, 1, 1, 0, 1]
            amounts = [1, 0, MAX, 8, MAX - 1, 9, 10, 1]
            pairs = [(ids[(seed+i) % 8], amounts[(seed+3*i) % 8]) for i in range(n)]
            yield seed, pairs
    for bad in (2, FLAG - 1, FLAG, FLAG + 1, FLAG + 2, 2*FLAG, 3*FLAG, MAX):
        for at in range(limit):
            pairs = [(FLAG if gloas and i % 2 else 0, 1) for i in range(limit)]
            pairs[at] = (bad, 1)
            yield at, pairs


def rows():
    for limit in (4, 16):
        for fork in range(3, 8):
            gloas = fork == 7
            for seed, pairs in cases(limit, gloas):
                init = [9, MAX, MAX-1, 8]
                init = init[seed % 4:] + init[:seed % 4]
                result = init.copy()
                status = 0
                for index, amount in pairs:
                    builder = gloas and bool(index & FLAG)
                    if builder:
                        index ^= FLAG
                    if index >= 2:
                        status, result = 31, init
                        break
                    k = index + 2 * builder
                    result[k] = max(0, result[k] - amount)
                yield [limit, fork, len(pairs), status, *init, *result,
                       *(v for pair in pairs for v in pair)]


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for row in rows():
            print(*row, sep=",", file=out)
