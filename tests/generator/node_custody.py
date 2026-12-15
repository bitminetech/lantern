"""Expected custody counts from unbounded integer arithmetic."""
import random
import sys


def cases():
    rng = random.Random(692197)
    top = 2**64 - 1
    for epoch in (0, 17, top - 1, top):
        for divisor in (0, 1, 2, 32_000_000_000, top):
            for limit, lower in ((128, 4), (0, top), (top, 0), (5, 5)):
                for case in range(16):
                    until = min(epoch + 1, top)
                    balances = [top, 1, 0, 32_000_000_000]
                    props = [[], [(0, epoch)], [(0, until)], [(0, until), (1, until)],
                             [(1, until)] * 5, [(top, until)], [(4, until), (2, until)],
                             [(3, until), (1, epoch)], [(3, until)] * 8]
                    if case < len(props):
                        records = props[case]
                    else:
                        balances = [rng.choice((1, 2**63, rng.getrandbits(64), 0, 32_000_000_000))
                                    for _ in range(case % 6)]
                        records = [(rng.randrange(7), rng.choice((0, epoch, until, top)))
                                   for _ in range(case % 9)]
                    active = [j for j, end in records if end > epoch]
                    total = sum(balances[j] for j in active if j < len(balances))
                    status = value = 0
                    if total > top:
                        status = 4
                    elif active and divisor == 0:
                        status = 60
                    elif active:
                        value = min(limit, max(lower, total // divisor))
                    yield [epoch, divisor, lower, limit, len(balances), len(records),
                           *balances, *(x for pair in records for x in pair), status, value]


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for vector in cases():
            print(*vector, sep=",", file=out)
