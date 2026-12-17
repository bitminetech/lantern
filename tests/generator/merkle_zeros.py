"""All zero-subtree roots needed by the Phase 0 genesis deposit frontier."""
import hashlib
from pathlib import Path
import sys

with Path(sys.argv[1]).open("w", encoding="ascii") as out:
    root = bytes(32)
    for level in range(40):
        for j, b in enumerate(root):
            print(32 * level + j, b, sep=",", file=out)
        root = hashlib.sha256(root + root).digest()
