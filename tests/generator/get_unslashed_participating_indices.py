"""Exercise both epoch choices, all flag bits, boundary slots and buffer errors."""
import sys

MASK = 2**64 - 1


def expected(n, slot, epoch, bit, salt, divisor):
    now = slot // divisor
    if epoch not in (now, max(0, now-1)):
        return (3, 0)
    selected = 0
    for j in range(n):
        start = (j + salt) % 9
        end = MASK if j % 3 else start + 4
        flags = (salt + 37*j + (73 if epoch == now else 0)) % 256
        if start <= epoch < end and (j+salt) % 5 and flags & (1 << bit):
            selected |= 1 << j
    return (0, selected)


def rows():
    for i in range(128):
        n = (0, 1, 7, 8, 17, 32, 61, 63)[(i*5 + i//8) % 8]
        slot = (0, 7, 8, 31, 32, 63, 64, 255, 256, 337, 551, MASK)[i % 12]
        divisor = (8, 32)[(i//12) % 2]
        now = slot // divisor
        epoch = (now, max(0, now-1), now, now+1, MASK, max(0, now-1))[(i//4) % 6]
        args = (n, slot, epoch, i % 8, (i*79+5) % 256)
        yield (*args, i % 19 == 1, i % 17 == 2, *expected(*args, 32), *expected(*args, 8))


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii") as out:
        for row in rows():
            print(",".join(str(int(x)) for x in row), file=out)
