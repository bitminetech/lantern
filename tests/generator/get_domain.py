"""Explicit epoch and BeaconState prefixes for ETHLIB getDomain."""
import hashlib
from pathlib import Path
import sys


def cases():
    yield bytes(44)
    yield b"\xff" * 44
    for i in range(352):
        yield (1 << i).to_bytes(44, "little")
    for i in range(286):
        yield hashlib.sha512(b"lantern_get_domain" + i.to_bytes(2, "little")).digest()[:44]


with Path(sys.argv[1]).open("w", encoding="ascii") as out:
    limit = (1 << 64) - 1
    epochs = [(0, 0), (0, 1), (1, 0), (limit, limit), (limit-1, limit), (limit, limit-1),
              (1 << 63, (1 << 63)-1), ((1 << 63)-1, 1 << 63), (1 << 63, 1 << 63)]
    for i, fields in enumerate(cases()):
        random = hashlib.sha256(i.to_bytes(2, "little")).digest()
        epoch, fork = epochs[i % len(epochs)] if i < 354 else (
            int.from_bytes(random[:8], "little"), int.from_bytes(random[8:16], "little"))
        state = random[:16] + fields[12:] + random[16:24] + fields[4:12] + fork.to_bytes(8, "little")
        version = fields[4:8] if epoch < fork else fields[8:12]
        chunks = version + bytes(28) + fields[12:]
        domain = fields[:4] + hashlib.sha256(chunks).digest()[:28]
        inputs = fields[:4] + bytes(4) + epoch.to_bytes(8, "little") + state
        print(",".join(map(str, inputs + chunks + domain)), file=out)
