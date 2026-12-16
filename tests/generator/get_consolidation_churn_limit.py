"""Consolidation churn before and after the separate Gloas quotient."""
import sys


def cases():
    top = 2**64 - 1
    for count, first, second, epoch in (
        (0, 0, 0, 0), (1, 999_999_999, 0, 0), (1, 1_000_000_000, 0, 1),
        (2, 1_999_999_999, 1, 2), (2, 12_345_678_999, 3_000_000_001, 3),
        (2, top - 1, 1, 2), (2, top, 1, 2), (2, top, top, 3),
    ):
        for minimum, balance_q, consolidation_q in (
            (0, 1, 2), (1_999_999_999, 2, 3), (128_000_000_000, 65536, 32768),
            (3_000_000_000, top, 1), (top, 1, top), (0, 4, 7)
        ):
            limit = 32 + 8 * count
            for room in (8, limit - 1, limit, 80):
                result = 0
                total = first + (second if epoch == 2 else 0)
                if room < limit:
                    status = 1
                elif total > top:
                    status = 4
                else:
                    status = 0
                    raw = max(minimum, max(total, 10**9) // balance_q)
                    result = raw - raw % 10**9
                separate = (max(total, 10**9) // consolidation_q // 10**9 * 10**9) if not status else 0
                for shared in (0, top, result, 1_234_567_890):
                    yield (count, first, second, epoch, minimum, balance_q, consolidation_q, room,
                           status, result - min(shared, result), shared, separate)


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for row in cases():
            print(*row, sep=",", file=out)
