"""Numeric gossip keys with long collision runs, wrapped probes and high bits."""
import csv
import random
import struct


def start(key):
    kind, a, b, c = key
    value = kind
    for word in (c, b, a):
        value = (value * 0xffffffff9e3779b1 + word) % 2**64
    return (value ^ (value >> 29)) % 64


def cases(find):
    rng = random.Random(23872)
    for case in range(512):
        n = case % 32
        rows = []
        before = bytearray(1392)
        struct.pack_into("<14Q", before, 0, 1392, 368, n, 1392, 0, 1392, 0, 1392, 0, 0, 112, 64, 1392, 0)
        taken = set()
        for i in range(n + 1):
            while True:
                kind = rng.randint(1, 12)
                a = rng.getrandbits(64)
                b = 0 if kind in (3, 4, 5, 9) else rng.getrandbits(64)
                c = rng.getrandbits(64) if kind in (7, 8, 10, 11) else 0
                key = (kind, a, b, c)
                if case // 32 < 4:
                    key = (8, 2**64 - 1, 2**63, rng.getrandbits(64))
                if case // 32 in (4, 5):
                    key = (7, 0, rng.getrandbits(64), 0)
                j = start(key)
                if key not in rows and (case // 32 >= 8 or j == 63):
                    break
            while j in taken:
                j = (j + 1) % 64
            if i < n:
                rows.append(key)
                taken.add(j)
                struct.pack_into("<4Q", before, 368 + 32*i, *key)
                struct.pack_into("<I", before, 112 + 4*j, i + 1)
        hit = int(find and n > 0 and case // 32 % 2 == 0)
        if hit:
            key = rows[-1 if case < 256 else rng.randrange(n)]
        after = before.copy()
        if not find:
            struct.pack_into("<Q", after, 16, n + 1)
            struct.pack_into("<4Q", after, 368 + 32*n, *key)
            struct.pack_into("<I", after, 112 + 4*j, n + 1)
        yield [*key, hit, *struct.unpack("<174Q", before), *struct.unpack("<174Q", after)]


def write(path, find):
    with open(path, "w", newline="") as stream:
        csv.writer(stream, lineterminator="\n").writerows(cases(find))
