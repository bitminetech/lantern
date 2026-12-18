"""Four-byte versions and genesis roots for the ETHLIB ForkData reference."""
import hashlib
from pathlib import Path
import sys


def cases():
    yield bytes(36)
    yield b"\xff" * 36
    for i in range(288):
        yield (1 << i).to_bytes(36, "little")
    for i in range(350):
        yield hashlib.sha512(b"lantern_compute_fork_data_root" + i.to_bytes(2, "little")).digest()[:36]


with Path(sys.argv[1]).open("w", encoding="ascii") as out:
    for fields in cases():
        chunks = fields[:4] + bytes(28) + fields[4:]
        print(",".join(map(str, chunks + hashlib.sha256(chunks).digest())), file=out)
