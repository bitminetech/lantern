"""Builder payment quorum, queue order, capacity, arithmetic and rotation vectors."""
import sys

MAX = 2**64 - 1


def rows():
    for i in range(128):
        n = (0, 1, 4, 16, 11, 9, 5, 2)[i % 8]
        slot = (0, 7, 8, 31, 32, 63, 64, 160, 256, MAX)[i % 10]
        prior = i % 5
        room = (0, 7, 8, 9, 31, 32, 33, 64, 32, 32, 32, 32)[(i+i//8) % 12]
        scratch = (8, 32+8*n-1, 32+8*n, 1048576, 40+8*n, 32+8*n, 32+8*n)[i % 7]
        items = []
        for j in range(n):
            activation = (0, slot//8, slot//32, 0, MAX)[(i+j) % 5]
            exit_epoch = (MAX, slot//8, slot//32, MAX, MAX, MAX)[(i+3*j) % 6]
            balance = (0, 1, 10**9, 2**38, 32000000000, 2**60)[(i+j) % 6]
            items.append((balance, activation, exit_epoch))
        if n >= 2 and i % 5 == 2:
            items[:2] = [(MAX-1, 0, MAX), (i % 4, 0, MAX)]
            room = 32
            scratch = 32+8*n
        sums = [sum(b for b, start, end in items if start <= slot//slots < end)
                for slots in (32, 8)]
        q, r = [max(10**9, min(MAX, total))//slots*6//10
                for total, slots in zip(sums, (32, 8))]
        options = [0, q-1, q, q+1, MAX, r-1, r, r+1]
        weights = [options[(j+i) % 8] for j in range(64)]
        if i % 11 in (0, 1):
            weights[:32] = [MAX if i % 11 else 0]*32
        row = [n, slot, prior, room, scratch]
        row += [v for item in items for v in item] + [0]*(3*(16-n)) + weights
        for slots, total, quorum in zip((32, 8), sums, (q, r)):
            mask = sum(1 << j for j in range(slots) if weights[j] >= quorum)
            row += [4, 0] if total > MAX else [0, mask]
        yield row


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii") as out:
        for row in rows():
            print(",".join(map(str, row)), file=out)
