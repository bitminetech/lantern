"""Gloas exit requests with boundary slots, first-match keys and checked pending balances."""
import sys

MAX = 2**64 - 1


def rows():
    for j in range(192):
        kind = j % 24
        n = 0 if kind == 0 else 1 + j % 7
        idx = max(0, n-1) if j%3 else n//2
        slot = (0, 7, 8, 31, 32, 63, 64, MAX)[j//24]
        delay = MAX if kind == 1 else (j*19) % 64
        final = 0 if kind == 2 else 11
        dep = 11 if kind == 3 else (12 if kind == 4 else 10)
        withdrawable = 123 if kind == 5 else MAX
        miss = (j*23)%48 if kind in (6, 7, 8) else 48
        different = (j*11)%20 if kind in (9, 10, 11) else 20
        # For a duplicate key, the later builder stays unchanged.
        duplicate = int(kind == 12 and idx+1 < n)
        queue = (0, 1, 2, 3, 4)[j%5]
        if kind in (13, 14, 15, 16):
            queue = 4
        w = MAX if kind in (14, 15, 16) else (17 if kind == 13 else 0)
        w2 = 1 if kind == 14 else 0
        pay = (15, 16, 63, 0)[j%4]
        amount = 1 if kind in (15, 16, 17, 18) else (MAX if kind == 19 else 0)
        second = int(kind == 19)
        row = [n, idx, slot, delay, final, dep, withdrawable, miss,
               different, duplicate, queue, w, w2, pay, amount, second]
        for slots in (32, 8):
            owed = w + w2 + (amount if pay < 2*slots else 0) + second
            eligible = n and dep < final and withdrawable == MAX and miss == 48 and different == 20
            epoch = slot//slots+delay
            error = eligible and (owed > MAX or (owed == 0 and epoch > MAX))
            row += [4 if error else 0, epoch if eligible and not owed and not error else withdrawable]
        yield row


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii") as out:
        for row in rows():
            print(",".join(map(str, row)), file=out)
