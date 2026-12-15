import sys


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for seed in range(16):
            for n in range(47):
                print(seed, n, n * 88, 0, max(0, n - 1), sep=",", file=out)
