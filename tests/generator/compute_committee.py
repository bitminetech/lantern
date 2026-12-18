"""Committee slicing, exact capacities, overflow and empty ranges."""
from hashlib import sha256
from pathlib import Path
import sys


def word(x):
    return x.to_bytes(8, "little")


def member(x, n, seed, rounds):
    for r in range(rounds):
        msg = seed + bytes([r])
        pivot = int.from_bytes(sha256(msg).digest()[:8], "little") % n
        flip = (pivot + n - x) % n
        p = max(x, flip)
        block = sha256(msg + (p//256).to_bytes(4, "little")).digest()
        if block[p//8 % 32] & (1 << (p % 8)):
            x = flip
    return x


def result(n, seed, values, i, c, size, rounds):
    start = n*i//c if c else 0
    stop = n*(i+1)//c if c else 0
    if c == 0:
        status = 5
    elif i == MAX or n*(i+1) > MAX:
        status = 4
    elif start < stop and stop > n:
        status = 5
    else:
        status = int(24+8*(stop-start) > size)
    xs = [] if status else [values[member(j, n, seed, rounds)] for j in range(start, stop)]
    return word(status) + word(len(xs)) + b"".join(xs).ljust(256, b"\0")


MAX = 2**64-1
cases = [
    (0, 0, 1, 24), (0, 9, 1, 24), (1, 0, 1, 32), (2, 0, 1, 40),
    (3, 0, 3, 32), (3, 1, 3, 32), (3, 2, 3, 32), (7, 1, 2, 56),
    (8, 0, 3, 40), (8, 2, 3, 48), (9, 0, 1, 96), (16, 0, 1, 280),
    (31, 2, 4, 280), (32, 0, 1, 280), (32, 0, 33, 24), (32, 32, 33, 32),
    (0, 0, 0, 8), (7, 1, 0, 24), (7, MAX, 0, 8), (0, MAX, 1, 8),
    (1, MAX, 1, 8), (2, 2**63-1, 1, 32), (32, 2**59, 1, 8), (31, MAX-1, MAX, 8),
    (1, MAX-1, MAX, 32), (3, MAX//3-1, MAX, 32), (1, MAX-1, 1, 8), (2, 2, 2, 32),
    (1, 4, 3, 24), (1, 5, 3, 24), (7, 3, 3, 8), (0, 0, 1, 16),
    (32, 0, 1, 272), (7, 2, 3, 40), (1, 0, 1, 24), (1, 0, 1, 8),
    (2, MAX//2-1, MAX, 24), (2, MAX//2, MAX, 24), (31, 0, MAX, 8), (3, 0, MAX, 24),
]
with Path(sys.argv[1]).open("w", encoding="ascii") as f:
    for k, (n, i, c, size) in enumerate(cases):
        seed = sha256(b"lantern_compute_committee" + bytes([k])).digest()
        values = [sha256(seed + bytes([j])).digest()[:8] for j in range(n)]
        row = seed + word(i) + word(c) + word(8+8*(k%3)) + word(size)
        row += word(24+8*n) + word(24) + word(n) + b"".join(values).ljust(256, b"\0")
        for rounds in (90, 10):
            row += result(n, seed, values, i, c, size, rounds)
        assert len(row) == 888
        print(*row, sep=",", file=f)
