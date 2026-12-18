"""Queue placement including zero rate, crossing an epoch, and each overflow site."""
import sys

TOP = 2**64 - 1
UNIT = 10**9


def placement(epoch, earliest, left, amount, rate):
    start = max(earliest, epoch + 5)
    available = rate if earliest < start else left
    if amount > available:
        if not rate:
            return 4, earliest, left
        more = (amount - available - 1) // rate + 1
        start += more
        available += more * rate
        if max(start, available) > TOP:
            return 4, earliest, left
    return 0, start, available - amount


def cases(consolidation):
    for count, x, y, epoch, lo, q, r, shared in (
        (0, 0, 0, 0, 0, 2, 7, 0),
        (0, 0, 0, 1, 4*UNIT, 1, 1, 2*UNIT),
        (1, 7*UNIT, 0, 3, 0, 3, 2, 1234567890),
        (1, TOP, 0, 2, 0, 1, 1, TOP),
        (2, TOP-1, 1, 2, TOP, 2, 2, 1),
        (2, TOP, 1, 2, 0, 1, 2, TOP),
        (2, 10*UNIT, UNIT, 2, 0, 2, 3, UNIT),
        (2, 1, TOP, 2**59-1, UNIT, 1, TOP, TOP),
    ):
        total = x + (y if epoch == 2 else 0)
        active = max(UNIT, total)
        base = max(lo, active // q) // UNIT * UNIT
        prior = base - min(shared, base) if consolidation else min(shared, base)
        later = max(0 if consolidation else lo, active // r) // UNIT * UNIT
        need = 32 + 8*count
        for room, earliest, left, amount in (
            (8, 0, 0, 1), (need-1, TOP, TOP, 0), (need, 0, 0, 0),
            (need, 0, TOP, 1), (need, 0, 7, TOP), (80, epoch+5, 3, 3),
            (need, epoch+5, 0, 0), (80, epoch+6, 0, 1),
            (80, epoch+7, 1, 3*UNIT+1), (80, epoch+7, 1, 3*UNIT+2),
            (80, TOP, 1, 2), (80, TOP, TOP, TOP), (need, TOP-1, 0, TOP),
            (need, epoch+5, TOP-1, TOP), (need, epoch+5, 0, TOP),
            (need, epoch+5, 100, 10),
        ):
            def answer(rate):
                if room < need:
                    return 1, 0, earliest, left
                if total > TOP:
                    return 0, 4, earliest, left
                return (0, *placement(epoch, earliest, left, amount, rate))
            yield (count, x, y, epoch, lo, q, r, room, shared, earliest, left, amount,
                   *answer(prior), *answer(later))


def write(consolidation):
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for row in cases(consolidation):
            print(*row, sep=",", file=out)


if __name__ == "__main__":
    write(False)
