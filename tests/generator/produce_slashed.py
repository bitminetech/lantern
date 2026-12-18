"""Generate well-framed public operation drafts, including ignored records and arbitrary padding."""
import random
import struct
import sys


def cases():
    rng = random.Random(40152)
    for k in range(512):
        x = [0, 1, 2**32-1, 2**32, 2**63, 2**64-1, rng.getrandbits(64)][k % 7]
        result = False
        called = False
        buf = bytearray()
        count = [0, 1, 1, 2, 3, 4, 7, 9][k % 8]
        for j in range(count):
            kind = (0, 5, 6, 7, 6, 5, 2**64-1)[(k//8 + j*3) % 7]
            if kind == 5:
                q = x if rng.randrange(3) == 0 else x ^ 1
                data = bytearray(rng.randbytes(416 if (k+j)%2 else 16))
                struct.pack_into("<Q", data, 8, q)
                result |= q == x
            elif kind == 6:
                called |= not result
                lists = []
                for i in (0, 1):
                    n = rng.choice((0, 1, 2, 5, 17))
                    vals = [x ^ (rng.getrandbits(64) or 1) for _ in range(n)]
                    if n and (k//2+j) & (1 << i):
                        vals[(0, n//2, n-1)[(k+j)%3]] = x
                    lists.append(vals)
                result |= all(x in xs for xs in lists)
                mid = 236 + 8*len(lists[0])
                data = bytearray(rng.randbytes(mid+228+8*len(lists[1])))
                struct.pack_into("<II", data, 0, 8, mid)
                for off, xs in zip((8, mid), lists):
                    struct.pack_into("<I", data, off, 228)
                    struct.pack_into(f"<{len(xs)}Q", data, off+228, *xs)
            else:
                data = rng.randbytes(rng.choice((0, 1, 7, 8, 11, 33, 64, 257)))
            buf += struct.pack("<QQ", kind, len(data)) + data + rng.randbytes(-len(data)%8)
        yield [x, len(buf), count, int(result), int(called), *struct.unpack(f"<{len(buf)//8}Q", buf)]


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for vector in cases():
            print(*vector, sep=",", file=out)
