"""Valid paths, root bit flips and unsigned index boundaries for ETHLIB SSZ."""
import hashlib
from pathlib import Path
import sys


with Path(sys.argv[1]).open("w", encoding="ascii") as out:
    for i in range(128):
        depth = i if i <= 96 else [0, 1, 5, 17, 32, 33, 63, 64, 65, 96][i % 10]
        data = hashlib.shake_256(b"lantern_is_valid_merkle_branch" + bytes([i])).digest(40+32*depth)
        index = [0, (1 << 64)-1, 1 << 63, int.from_bytes(data[:8], "little")][i % 4]
        leaf, siblings = data[8:40], data[40:]
        root = leaf
        for j in range(depth):
            node = siblings[32*j:32*j+32]
            root = hashlib.sha256(node+root if index >> j & 1 else root+node).digest()
        inputs = depth.to_bytes(8, "little") + index.to_bytes(8, "little") + leaf + siblings
        print(",".join(map(str, inputs + root + b"\x01")), file=out)
        bad = bytearray(root)
        bad[i % 32] ^= 1 << ((i // 32 + i) % 8)
        print(",".join(map(str, inputs + bad + b"\x00")), file=out)
