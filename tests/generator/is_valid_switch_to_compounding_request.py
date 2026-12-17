"""Exercise each key and address byte, duplicate keys and epoch boundaries."""
import sys


def cases():
    far = 2**64 - 1
    for i in range(256):
        seed = (i * 137) % 256
        if i < 116:
            yield 8, 7, 0, seed, i, 1, 31, 0, far, 0, 0
            continue
        count = (0, 1, 8, 16)[i % 4]
        pos = (0, 0, 1, 15)[i % 4]
        duplicate = int(count == 8 and i % 8 == 2)
        slot = (0, 7, 8, 31, 32, 33, far, far-1)[(i//4) % 8]
        prefix, activation, leave = (
            (1, 0, far), (0, 0, far), (2, 0, far), (255, 0, far),
            (1, slot//32, far), (1, slot//32+1, far),
            (1, slot//8, far), (1, slot//8+1, far),
            (1, 0, far-1), (1, 0, 0), (1, far, far),
        )[(i//4) % 11]
        def valid(width):
            return int(count and prefix == 1 and activation <= slot//width and leave == far)
        yield count, pos, duplicate, seed, 116, prefix, slot, activation, leave, valid(32), valid(8)


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for row in cases():
            print(*row, sep=",", file=out)
