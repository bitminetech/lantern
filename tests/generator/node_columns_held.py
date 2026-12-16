"""Independent set-membership oracle on complete (root, index) pairs."""
from pathlib import Path
from random import Random
import sys


def vectors():
    rng = Random(97405)
    for k in range(128):
        root = tuple(rng.getrandbits(64) for _ in range(4))
        mask = (1 << k) | (1 << (k ^ 64))
        other = list(root)
        other[k % 4] ^= 1 << (k // 2)
        valid = (root, k, 2)
        yield root, mask, [valid, valid, (root, k + 128, 2), (root, k ^ 64, 1)]
        yield root, mask, [(tuple(other), k, 2), (root, k ^ 64, 2), (root, k, 3)]
    for mask in (0, 1, 1 << 63, 1 << 64, 1 << 127, (1 << 128) - 1,
                 rng.getrandbits(128), rng.getrandbits(128)):
        root = tuple(rng.getrandbits(64) for _ in range(4))
        full = [(root, i, 2) for i in range(128) if mask >> i & 1]
        yield root, mask, []
        yield root, mask, full[::-1]
        yield root, mask, full[1:] + [(root, 128, 2), (root, (1 << 64) - 1, 2)]
        yield root, mask, full + [(root, 127, 2), (root, 63, 2), (root, 0, 2)]


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for key, mask, blobs in vectors():
            held = {(root, idx) for root, idx, status in blobs if status == 2}
            missing = sum(1 << i for i in range(128) if mask >> i & 1 and (key, i) not in held)
            table = []
            for root, idx, status in blobs:
                table.extend((*root, idx, 7, 13, status, 110))
            low = (1 << 64) - 1
            query = [256, len(blobs)] + [0xaaaaaaaaaaaaaaaa] * 21 + [mask & low, mask >> 64]
            print(*query, *key, *table, missing & low, missing >> 64, sep=",", file=out)
