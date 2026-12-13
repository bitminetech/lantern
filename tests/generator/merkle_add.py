#!/usr/bin/env python3
"""Write standalone lantern_merkle_add vectors with independent SHA-256 expectations."""

from functools import reduce
import hashlib
import random
import struct
import sys
from pathlib import Path

def generate(path: Path) -> None:
    randomizer = random.Random(0x6d65726b6c65)
    limit = (1 << 64) - 1
    old_counts = {0, limit}
    for carry in range(1, 64):
        for n in ((1 << carry) - 2, (1 << carry) - 1, 1 << carry):
            old_counts.add(n)
            old_counts.add(n | (1 << 63))
    old_counts.update(randomizer.getrandbits(64) for _ in range(40))
    with path.open("wb") as f:
        for old in sorted(old_counts):
            roots = [randomizer.randbytes(32) for _ in range(40)]
            leaf = randomizer.randbytes(32)
            count = (old + 1) & limit
            height = (count & -count).bit_length() - 1 if count else 64
            new_roots = roots.copy()
            if height < len(roots):
                new_roots[height] = reduce(lambda node, left: hashlib.sha256(left + node).digest(),
                                           roots[:height], leaf)
            f.write(struct.pack("<Q", old) + b"".join(roots) + leaf +
                    struct.pack("<Q", count) + b"".join(new_roots))
    print(f"{len(old_counts)} direct guard, ABI, count and branch-table cases")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit(f"usage: {sys.argv[0]} VECTOR_FILE")
    generate(Path(sys.argv[1]))
