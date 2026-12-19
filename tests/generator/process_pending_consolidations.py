"""Pending consolidation transfers, checked overflow and overlapping queue moves."""
import sys

MAX = 2**64 - 1
LIMIT = 16


def expected(items, queue, slot, divisor):
    balances = [item[-1] for item in items]
    epoch = slot // divisor + 1
    processed = 0
    for source, target in queue:
        effective, slashed, withdraw, _ = items[source]
        if not slashed:
            if withdraw > epoch:
                break
            move = min(effective, balances[source])
            if source != target:
                if balances[target] + move > MAX:
                    return [4, 0, *balances]
                balances[source] -= move
                balances[target] += move
        processed += 1
    return [0, processed, *balances]


def rows():
    for i in range(128):
        slot = (0, 7, 8, 31, 32, 63, 64, 160, 192, 255, 256, 337, 551, MAX)[i % 14]
        n = (1, 2, 7, 8, 15, 16, 5, 12)[i % 8] if i else 0
        pairs = (0, 1, 7, 8, 15, 16, 5, 12)[(i*5 + i//8) % 8]
        epoch = slot // (32 if i % 3 else 8) + 1
        items = []
        for j in range(n):
            k = i + j
            effective = (0, 1, 3, 16, MAX, 999, 2)[k % 7]
            withdraw = (MAX, epoch, epoch+1, 0, 1, 0, 0)[(i*5+j) % 7]
            balance = (0, 1, 3, 16, 17, 999, MAX, MAX-4, 8)[k % 9]
            items.append((effective, k % 6 == 0, withdraw, balance))
        queue = [((j+i//3) % n, (j*j+i+1) % n) for j in range(pairs)]
        if i in (3, 4, 5):
            items[:4] = [(7, 0, 0, 9), (9, 0, 0, 2), (0, 0, 0, MAX), (5, 0, MAX, 1)]
            queue = [[(0, 1), (1, 2)], [(0, 0), (0, 1), (1, 0)] * 5,
                     [(0, 1), (3, 2)] + [(2, 1)] * 14][i-3]
        row = [n, slot, len(queue)]
        row += [v for item in items for v in item] + [0] * (4*(LIMIT-n))
        row += [v for pair in queue for v in pair] + [0] * (2*(LIMIT-len(queue)))
        for divisor in (32, 8):
            row += expected(items, queue, slot, divisor) + [0]*(LIMIT-n)
        yield row


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii") as out:
        for row in rows():
            print(",".join(str(int(x)) for x in row), file=out)
