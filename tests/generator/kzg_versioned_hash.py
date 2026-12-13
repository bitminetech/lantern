#!/usr/bin/env python3
"""Generate 48-byte commitment and 32-byte EIP-4844 versioned hash pairs."""
import argparse
from hashlib import sha256, shake_256
from pathlib import Path


def commitments():
    yield bytes(48)
    yield bytes([255]) * 48
    yield bytes([0xC0]) + bytes(47)  # Compressed point at infinity.
    yield bytes(range(48))
    yield bytes(reversed(range(48)))
    for i in range(48):
        value = bytearray(48)
        value[i] = 1 << (i % 8)
        yield bytes(value)
    for i in range(32):
        label = b"lantern kzg versioned hash fixture " + i.to_bytes(2, "little")
        yield shake_256(label).digest(48)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    # EIP-4844 Helpers, kzg_to_versioned_hash. No curve validation is performed.
    args.output.write_bytes(b"".join(c + b"\x01" + sha256(c).digest()[1:] for c in commitments()))


if __name__ == "__main__":
    main()
