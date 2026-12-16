"""Packed SSZ inclusion across matching, mismatched and repeated gossip keys."""
import csv
import random
import struct
import sys


def cases():
    rng = random.Random(807)
    lengths = [0, 1, 2, 7, 8, 9, 15, 16, 17, 63, 64, 65, 127, 128, 129,
               255, 256, 257, 511, 512, 513, 1023, 1024, 2047, 2048, 2049, 2112]
    for case in range(512):
        size = lengths[case % len(lengths)] if case < 432 else rng.randrange(2049)
        count = 0 if case < 8 else 1 + case % 4
        kind = 1 + case % 2
        root = [rng.getrandbits(64) for _ in range(4)]
        a, b = rng.getrandbits(64), rng.getrandbits(64)
        value = rng.getrandbits(size)
        if size and case % 3 == 0:
            value |= 1 << (size - 1)
        query = [kind, *root, a, b, size]
        seen = bytearray(1400)
        struct.pack_into("<14Q", seen, 0, len(seen), 120, 0, 120, count, 1400, 0,
                         1400, 0, 0, 112, 1, 1400, 0)
        found = False
        for i in range(count):
            header = query.copy()
            mode = (case // 3 + 5 * i) % 13
            if mode < 8:
                header[mode] ^= 1 << (case % 64)
            if header[-1] > 2048:
                header[-1] = 2048
            bits = (rng.getrandbits(2048) | value) & ((1 << header[-1]) - 1)
            if mode in (8, 9, 10) and size:
                bits &= ~(1 << (0 if mode == 8 else size - 1 if mode == 9 else size // 2))
            if mode == 11:
                bits = value & ((1 << header[-1]) - 1)
            start = 120 + 320 * i
            struct.pack_into("<8Q", seen, start, *header)
            seen[start + 64:start + 320] = bits.to_bytes(256, "little")
            found |= header == query and bits & value == value
        yield (*struct.unpack("<175Q", seen), kind, a, b, size, *root,
               *struct.unpack("<33Q", value.to_bytes(264, "little")), int(found))


if __name__ == "__main__":
    with open(sys.argv[1], "w", newline="") as stream:
        csv.writer(stream, lineterminator="\n").writerows(cases())
