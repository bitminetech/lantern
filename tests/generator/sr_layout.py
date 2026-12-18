"""State cache vectors computed from the tree definitions, independent of descriptor encoding."""
import sys


def trees(mainnet, gloas, validators):
    slots, history, mixes, slashings, votes, withdrawals, ptc = (
        (32, 8192, 65536, 8192, 64, 16, 512) if mainnet else (8, 64, 64, 64, 4, 4, 16))
    fixed = [(history, 0), (history, 0), (mixes, 0), (slashings//4, 0),
             (4096, 0), (votes*slots, 72), (65536, 64)]
    dynamic = [(validators, 128)] + [((validators+3)//4, 0)]*2 + [((validators+31)//32, 0)]*2
    pending = [(262144, 192), (65536, 24), (65536, 16)]
    lookahead = [(2*slots//4, 0)]
    if not gloas:
        return dynamic + fixed + pending + lookahead
    result = fixed + lookahead + [(2*slots, 56), (3*slots, ptc*8)]
    for total, width in dynamic + pending + [(65536, 96), (65536, 40), (withdrawals, 48)]:
        for k in range(14):
            left = (4**k-1)//3
            right = (4**(k+1)-1)//3
            result.append((max(0, min(total, right)-left), width))
    return result


def layout(rows):
    cursor = 24 + 48*len(rows)
    headers = []
    for capacity, width in rows:
        sizes = [(capacity+(1 << j)-1) >> j for j in range(max(0, capacity-1).bit_length()+1)]
        dirty = cursor + 32*sum(sizes)
        copies = dirty + 8*sum((n+63)//64 for n in sizes)
        headers.extend((capacity, 0, cursor, dirty, copies if width else 0, width))
        cursor = copies + capacity*width
    return [cursor, len(rows), *headers]


def cases():
    counts = {0, 1, 2, 3, 4, 5, 31, 32, 33, 63, 64, 65, 2**40}
    for k in range(1, 15):
        for scale in (1, 4, 32):
            edge = scale*((4**k-1)//3)
            counts.update([edge-1, edge, edge+1])
    for k in (7, 12, 19, 24, 32, 39):
        counts.update([2**k-1, 2**k, 2**k+1])
    for mainnet in range(2):
        for gloas in range(2):
            for n in sorted(counts):
                init = int(n in (0, 65, 4097))
                yield [mainnet, gloas, n, init, *layout(trees(mainnet, gloas, n))]


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii") as out:
        for row in cases():
            print(*row, sep=",", file=out)
