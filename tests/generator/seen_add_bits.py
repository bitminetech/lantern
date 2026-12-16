"""Append to each possible row of a four-record table with dirty vacant slots."""
import csv
import random
import struct
import sys


def cases():
    rng = random.Random(808)
    lengths = [0, 1, 2, 7, 8, 9, 15, 16, 17, 63, 64, 65, 127, 128, 129,
               255, 256, 257, 511, 512, 513, 1023, 1024, 2047, 2048]
    for case in range(512):
        size = lengths[case % len(lengths)] if case < 400 else rng.randrange(2049)
        count = case % 4
        kind = 1 + case // 4 % 2
        root = [rng.getrandbits(64) for _ in range(4)]
        a, b = rng.getrandbits(64), rng.getrandbits(64)
        bits = rng.getrandbits(size).to_bytes(256, "little")
        seen = bytearray(rng.randbytes(1400))
        struct.pack_into("<15Q", seen, 0, len(seen), 120, 0, 120, count, 1400, 0,
                         1400, 0, 0, 112, 1, 1400, 0, 0)
        for i in range(count):
            n = rng.randrange(2049)
            struct.pack_into("<Q", seen, 120 + 320 * i, 1 + i % 2)
            struct.pack_into("<Q256s", seen, 176 + 320 * i, n,
                             rng.getrandbits(n).to_bytes(256, "little"))
        before = struct.unpack("<175Q", seen)
        struct.pack_into("<Q", seen, 32, count + 1)
        struct.pack_into("<8Q256s", seen, 120 + 320 * count, kind, *root, a, b, size, bits)
        yield (*before, kind, a, b, size, *root, *struct.unpack("<32Q", bits),
               *struct.unpack("<175Q", seen))


if __name__ == "__main__":
    with open(sys.argv[1], "w", newline="") as stream:
        csv.writer(stream, lineterminator="\n").writerows(cases())
