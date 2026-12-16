"""Gloas attestation history window, checked addition and root comparison."""
import sys

MAX = 2**64 - 1


def case(slot, current, now, previous):
    vector = [slot, current, now, previous, (slot ^ current ^ now) & 255]
    for period in (8192, 64):
        if slot == 0:
            vector.extend([0, 1])
        elif slot >= current:
            vector.extend([2, 0])
        elif slot + period > MAX:
            vector.extend([4, 0])
        elif current >= slot + period:
            vector.extend([2, 0])
        else:
            vector.extend([0, int(now == 32 and previous < 32)])
    return vector


def vectors():
    for slot in (0, 1, 63, 64, 65, 8191, 8192, 8193, MAX - 8192,
                 MAX - 8191, MAX - 64, MAX - 63, MAX - 1, MAX):
        for delta in (-1, 0, 1, 63, 64, 65, 8191, 8192, 8193):
            yield case(slot, min(MAX, max(0, slot + delta)), 32, 31)
    for flip in range(33):
        yield case(64, 65, flip, 0)
        yield case(8192, 8193, 32, flip)
        yield case(8191, 8192, flip, 32)


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for vector in vectors():
            print(*vector, sep=",", file=out)
