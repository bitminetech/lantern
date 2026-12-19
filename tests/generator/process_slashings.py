"""Slashing sums, fork rates, saturating debits and checked arithmetic."""
import sys

MAX = 2**64 - 1
INC = 10**9


def outcome(items, slot, a, b, slots, factor, electra):
    epoch = slot//slots
    due = epoch + (4096 if slots == 32 else 32)
    total = max(INC, sum(x[0] for x in items if x[1] <= epoch < x[2]))
    rate = (a+b)*factor
    result = [x[5] for x in items]
    error = total > MAX or rate > MAX
    rate = min(rate, total)
    if electra:
        rate //= total//INC
    for j, (amount, _, _, slashed, withdrawable, balance) in enumerate(items):
        if error or not slashed or withdrawable != due:
            continue
        debit = (amount//INC)*rate
        if debit > MAX:
            error = True
            break
        if not electra:
            debit = debit//total*INC
        if debit > MAX:
            error = True
            break
        result[j] = max(0, balance-debit)
    return [4 if error else 0] + result + [0]*(16-len(result))


def rows():
    for i in range(128):
        n = (0, 1, 2, 16, 7, 6, 13, 5)[i % 8]
        slot = (0, 7, 8, 31, 32, 63, 64, 160, 256, MAX)[i % 10]
        scratch = (8, 32+8*n-8, 32+8*n, 1048576, 40+8*n, 32+8*n, 32+8*n)[i % 7]
        a, b = [(0, 0), (INC, 3*INC), (1, MAX), (MAX//3, 1), (4, 1), (0, 8*INC),
                (0, MAX), (0, MAX//2), (32*INC, 1), (100000001, 1), (MAX//3, 0)][i % 11]
        items = []
        for j in range(n):
            start = (0, slot//8, slot//32, 0, MAX)[(i+j) % 5]
            end = (MAX, slot//8, slot//32, MAX, MAX, MAX)[(i+3*j) % 6]
            balance = (0, 1, INC, 2**38, 32*INC, MAX)[(i+j) % 6]
            eff = (0, INC-1, INC, 32*INC, 2048*INC, 2**60, 32*INC+1)[(i+j) % 7]
            due = (slot//32+4096, slot//8+32, 0)[(i+j) % 3]
            items.append((eff, start, end, int((2*j+i) % 5 != 0), due, balance))
        if n >= 2 and i % 5 == 2:
            items[0] = (MAX, 0, MAX, 1, slot//32+4096, MAX)
            items[1] = (i % 4, 0, MAX, 1, slot//8+32, MAX)
        if i in (3, 11, 19, 27, 35, 43, 51, 59):
            a, b, scratch = 2*INC, 1, 32+8*n
            items = [(eff, 0, MAX, 1, slot//32+4096 if j%2 else slot//8+32, 7*INC)
                     for j, eff in enumerate([INC, INC, MAX-2*INC, 0] + [0]*12)]
            if i >= 35:
                items[3], items[2] = items[2], items[3]
                items[3] = items[3][:4]+(slot//32+4096, MAX)
        row = [n, slot, a, b, scratch]
        row += [v for item in items for v in item] + [0]*(6*(16-n))
        for slots, factor in ((32, 1), (32, 2), (32, 3), (8, 2), (8, 3)):
            row += outcome(items, slot, a, b, slots, factor, False)
            if factor == 3:
                row += outcome(items, slot, a, b, slots, factor, True)
        yield row


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii") as out:
        for row in rows():
            print(",".join(map(str, row)), file=out)
