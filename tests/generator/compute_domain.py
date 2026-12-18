"""Four-byte domain types, versions and genesis roots for ETHLIB computeDomain."""
import hashlib
from pathlib import Path
import sys


def cases():
    yield bytes(40)
    yield b"\xff" * 40
    for i in range(320):
        yield (1 << i).to_bytes(40, "little")
    for i in range(318):
        yield hashlib.sha512(b"lantern_compute_domain" + i.to_bytes(2, "little")).digest()[:40]


with Path(sys.argv[1]).open("w", encoding="ascii") as out:
    for fields in cases():
        chunks = fields[4:8] + bytes(28) + fields[8:]
        domain = fields[:4] + hashlib.sha256(chunks).digest()[:28]
        print(",".join(map(str, fields[:4] + chunks + domain)), file=out)
