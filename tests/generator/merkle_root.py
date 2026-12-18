"""Frontier roots with arbitrary inactive nodes and boundary leaf counts."""
import hashlib
from pathlib import Path
import sys


zeros = [bytes(32)]
for _ in range(39):
    zeros.append(hashlib.sha256(zeros[-1] * 2).digest())

with Path(sys.argv[1]).open("w", encoding="ascii") as out:
    for i in range(256):
        depth = i % 41 if i < 164 else (40, 32)[i % 2]
        data = hashlib.shake_256(b"lantern_merkle_root" + bytes([i])).digest(1288)
        size = [0, 1, (1 << depth) - 1, 1 << depth, (1 << 64) - 1, 1 << 63,
                int.from_bytes(data[:8], "little")][i % 7]
        branches = data[8:]
        v = zeros[0]
        for j in range(depth):
            other = branches[32*j:32*j + 32]
            v = hashlib.sha256(other + v if size >> j & 1 else v + zeros[j]).digest()
        root = hashlib.sha256(v + size.to_bytes(32, "little")).digest()
        inputs = depth.to_bytes(8, "little") + size.to_bytes(8, "little") + branches
        print(",".join(map(str, inputs + b"".join(zeros) + root)), file=out)
