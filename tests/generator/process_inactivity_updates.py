"""Exercise eligibility, target flags, leak boundaries and checked score updates."""
import sys

MAX = 2**64 - 1
LIMIT = 16


def expected(items, slot, finalized, bias, recovery, divisor):
    scores = [item[-1] for item in items]
    now = slot // divisor
    if now:
        previous = now - 1
        for i, (start, end, slashed, withdraw, flag, score) in enumerate(items):
            active = start <= previous < end
            if not (active or slashed and now < withdraw):
                continue
            hit = active and not slashed and flag & 2
            value = max(0, score-1) if hit else score + bias
            if finalized > previous or value > MAX:
                return [4, *scores]
            if previous - finalized <= 4:
                value = max(0, value - recovery)
            scores[i] = value
    return [0, *scores]


def rows():
    for i in range(128):
        slot = (0, 7, 8, 31, 32, 63, 64, 160, 192, 255, 256, 337, 551, MAX)[i % 14]
        n = (0, 1, 7, 8, 15, 16, 5, 12)[(i*5 + i//8) % 8]
        epoch = slot // (32 if i % 3 else 8)
        finalized = (max(0, epoch-5), max(0, epoch-6), 0, epoch, 0, MAX, 1)[(i//2) % 7]
        bias = (4, 0, 4, MAX, 8, 3, 1)[(i//3) % 7]
        recovery = (16, 0, 3, MAX, 1)[(i//4) % 5]
        items = []
        for j in range(n):
            k = i + j
            start = (0, 0, epoch, max(0, epoch-1), 1, 0)[k % 6]
            end = (MAX, epoch, epoch+1, MAX, max(1, epoch-1))[k % 5]
            withdraw = (MAX, epoch, epoch+1)[k % 3]
            score = (0, 1, 3, 16, 17, 999, MAX, MAX-4, 8)[k % 9]
            items.append((start, max(start, end), k % 4 == 0, withdraw, (k*13) % 256, score))
        header = [n, slot, finalized, bias, recovery, i % 13 == 1]
        row = [v for item in items for v in item] + [0] * (6*(LIMIT-n))
        for divisor in (32, 8):
            row += expected(items, slot, finalized, bias, recovery, divisor) + [0]*(LIMIT-n)
        yield header + row


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii") as out:
        for row in rows():
            print(",".join(str(int(x)) for x in row), file=out)
