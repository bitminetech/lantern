"""Thresholds, slot bounds and all four checkpoint finalization rules."""
import sys

MAX = 2**64 - 1


def outcome(slots, history, slot, total, prev, curr, flags, old_prev, old_curr):
    epoch = slot // slots
    bits = (flags * 2) & 14
    selected = 0
    finalized = 0
    if prev*3 > MAX or total*2 > MAX:
        return 4, 0, 0, 0
    for weight, e, mask in [(prev, max(epoch-1, 0), 2), (curr, epoch, 1)]:
        if weight*3 > MAX:
            return 4, 0, 0, 0
        if weight*3 >= total*2:
            first = e*slots
            if first >= slot:
                return 2, 0, 0, 0
            if first+history > MAX:
                return 4, 0, 0, 0
            bits |= mask
            selected = e+1
    for mask, gap, source, index in [(14, 3, old_prev, 1), (6, 2, old_prev, 1),
                                     (7, 2, old_curr, 2), (3, 1, old_curr, 2)]:
        if bits & mask == mask:
            if source+gap > MAX:
                return 4, 0, 0, 0
            if source+gap == epoch:
                finalized = index
    return 0, bits, selected, finalized


def rows():
    for i in range(128):
        slot = 321 if i < 64 else (0, 1, 8, 31, 32, 64, 65, 320, MAX, MAX-32,
                                  MAX-8191, MAX-8192, 8193, 8225, 8192, 8321)[i % 16]
        epoch = slot // (32 if i % 4 < 2 else 8)
        prev = max(0, epoch - (3 if i % 2 else 2))
        curr = max(0, epoch - (2 if i % 2 else 1))
        total, left, right = 3, 1 + ((i >> 4) & 1), 1 + ((i >> 5) & 1)
        if i >= 64:
            left, right = [(2, 2), (2, 1), (1, 2), (3, 3)][(i-64)//16]
        if i >= 112:
            total, left, right, prev, curr = [
                (MAX, 2, 2, 0, 0), (3, MAX, 1, 0, 0), (3, 2, MAX, 0, 0),
                (3, 1, MAX//3+1, 0, 0), (MAX//2, MAX//3, MAX//3, 0, 0),
                (MAX//2+1, 1, 1, 0, 0), (3, 2, 2, MAX, 0), (3, 2, 2, MAX-2, 0),
                (0, 0, 0, 0, 0), (3, 2, 2, 0, MAX), (3, 2, 2, MAX-1, 0),
                (3, 2, 2, 0, MAX-1), (3, 2, 2, 0, MAX), (3, 2, 2, MAX, MAX),
                (3, 2, 2, MAX-2, MAX-2), (3, 2, 2, MAX-3, MAX-2)][i-112]
        raw = [slot, total, left, right, i % 16, prev, curr]
        yield raw + list(outcome(32, 8192, *raw)) + list(outcome(8, 64, *raw))


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii") as out:
        for row in rows():
            print(",".join(map(str, row)), file=out)
