"""Independent set-membership oracle on complete (root, index) pairs."""
from pathlib import Path
from random import Random
import sys


def vectors():
    rng = Random(97405)
    for wanted in (1, 2, 3, 6, 9, 15, 16, 31, 32, 33, 63, 64):
        root = tuple(rng.getrandbits(64) for _ in range(4))
        full = [(root, i, 2) for i in range(wanted)]
        k = rng.randrange(wanted)
        rest = full[:k] + full[k+1:]
        for rows in ([], full, full[::-1], rest, rest + rest[:3],
                     full + [full[k], (root, wanted, 2), (root, 64, 2)]):
            yield root, wanted, rows
        for idx in (k + 64, k + 128, (1 << 64) - 1, (1 << 63) + k):
            yield root, wanted, rest + [(root, idx, 2)]
        for status in (0, 1, 3, (1 << 64) - 1):
            yield root, wanted, [(root, k, status)] + rest
        for lane in range(4):
            for shift in (0, 63):
                other = list(root)
                other[lane] ^= 1 << shift
                rows = rest + [(tuple(other), k, 2)]
                rng.shuffle(rows)
                yield root, wanted, rows


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for key, n, blobs in vectors():
            held = {(root, idx) for root, idx, status in blobs if status == 2}
            flag = int(all((key, i) in held for i in range(n)))
            table = []
            for root, idx, status in blobs:
                table.extend((*root, idx, 7, 13, status, 110))
            print(n, len(blobs), *key, *table, flag, sep=",", file=out)
