"""Shuffle boundary and capacity vectors with independently computed permutations."""
from hashlib import sha256
from pathlib import Path
import sys


def le64(x):
    return x.to_bytes(8, "little")


def evaluate(count, seed, rounds, status):
    if status:
        return le64(status) + bytes(2560)
    xs = list(range(count))
    for j in range(rounds if count else 0):
        message = seed + bytes([j])
        pivot = int.from_bytes(sha256(message).digest()[:8], "little") % count
        hashes = [sha256(message + k.to_bytes(4, "little")).digest()
                  for k in range((count+255)//256)]
        for i, x in enumerate(xs):
            flip = (pivot + count - x) % count
            p = max(x, flip)
            if (hashes[p//256][(p//8) % 32] >> (p % 8)) & 1:
                xs[i] = flip
    return le64(0) + b"".join(map(le64, xs)).ljust(2560, b"\0")


with Path(sys.argv[1]).open("w", encoding="ascii") as output:
    for i in range(32):
        seed = sha256(b"lantern_compute_shuffled_permutation" + bytes([i])).digest()
        count = [0, 1, 2, 7, 8, 9, 16, 31, 63, 128, 249, 255, 256, 257, 258, 320,
                 0, 1, 2, 255, 256, 257, 258, 320, 2**40, 2**40+1, 2**64-1,
                 2**63, 0, 257, 256, 320][i]
        need = 8 + 32*((count+255)//256)
        size = 24 + 8*count
        work = min(need, 72)
        out = min(size, 2584)
        if 16 <= i < 24:
            if i % 2:
                work -= 8
            else:
                out -= 8
        if i >= 28:
            work, out = 88, 2600
        status = 5 if count > 2**40 else int(work < need or out < size)
        msg = le64(count) + seed + le64(work) + le64(out)
        row = msg + evaluate(count, seed, 90, status) + evaluate(count, seed, 10, status)
        print(*row, sep=",", file=output)
