"""Public shuffle seeds with boundary counts and independently computed results."""
from hashlib import sha256
from pathlib import Path
import sys


def le64(x):
    return x.to_bytes(8, "little")


def evaluate(index, count, seed, rounds):
    if index >= count or count > 2**40:
        return le64(5) + le64(0)
    for j in range(rounds):
        message = seed + bytes([j])
        pivot = int.from_bytes(sha256(message).digest()[:8], "little") % count
        flip = (pivot + count - index) % count
        position = max(index, flip)
        bucket = sha256(message + (position // 256).to_bytes(4, "little")).digest()
        if (bucket[(position // 8) % 32] >> (position % 8)) & 1:
            index = flip
    return le64(0) + le64(index)


with Path(sys.argv[1]).open("w", encoding="ascii") as output:
    for i in range(128):
        seed = sha256(b"lantern_compute_shuffled_index" + bytes([i])).digest()
        count = [0, 1, 2, 3, 255, 256, 257, 65537, 2**32, 2**39, 2**40-1, 2**40,
                 2**40+1, 2**63, 2**64-1, int.from_bytes(seed[:5], "little")][i % 16]
        index = [0, max(0, count-1), count, min(count+1, 2**64-1), 2**64-1,
                 int.from_bytes(seed[7:15], "little") % max(1, count),
                 count // 2, min(256, max(0, count-1))][i // 16]
        msg = le64(index) + le64(count) + seed
        row = msg + evaluate(index, count, seed, 90) + evaluate(index, count, seed, 10)
        print(*row, sep=",", file=output)
