#!/usr/bin/env python3
"""Compute SHA-at ABI vectors and Gloas caller vectors from FIPS 180-4 and EIP-7685."""

import argparse
from hashlib import sha256
from itertools import product
from pathlib import Path
import subprocess

WIDTHS = (192, 76, 116, 184, 68)


def c_bytes(value):
    return "{" + ", ".join(f"0x{byte:02x}" for byte in value) + "}"


def repeat(length):
    return bytes((3 + i * 29) & 255 for i in range(length))


def keccak(data):
    return subprocess.run(["openssl", "dgst", "-keccak-256", "-binary"], input=data,
                          capture_output=True, check=True).stdout


def rlp_prefix(size, short, long):
    if size < 56:
        return bytes([short + size])
    encoded = size.to_bytes((size.bit_length() + 7) // 8, "big")
    return bytes([long + len(encoded)]) + encoded


def rlp_bytes(value):
    if len(value) == 1 and value[0] < 128:
        return value
    return rlp_prefix(len(value), 0x80, 0xb7) + value


def list_header(counts):
    cursor = 4 * len(counts)
    header = bytearray()
    parts = []
    requests = []
    for kind, (count, width) in enumerate(zip(counts, WIDTHS, strict=True)):
        header.extend(cursor.to_bytes(4, "little"))
        field = bytes((kind * 19 + i * 29) & 255 for i in range(count * width))
        parts.append(field)
        cursor += len(field)
        if field:
            requests.append(bytes([kind]) + field)
    return bytes(header) + b"".join(parts), requests


def execution_header(requests):
    empty_trie = keccak(b"\x80")
    requests_hash = sha256(b"".join(sha256(request).digest() for request in requests)).digest()
    fields = [
        bytes(32), keccak(b"\xc0"), bytes(20), bytes(32), empty_trie, bytes(32),
        bytes(256), b"", b"", b"", b"", b"", b"", bytes(32), bytes(8), b"", empty_trie,
        b"", b"", bytes(32), requests_hash, keccak(b""), b"",
    ]
    body = b"".join(map(rlp_bytes, fields))
    return rlp_prefix(len(body), 0xc0, 0xf7) + body


def caller_rows():
    cases = {(0, 0, 0, 0, 0), (0, 0, 0, 0, 16)}
    residues = set()
    for counts in product(range(3), repeat=5):
        position = 0
        for count, width in zip(counts, WIDTHS, strict=True):
            if count:
                residue = position % 8
                if residue not in residues:
                    cases.add(counts)
                    residues.add(residue)
                position += 9 + width * count
    assert residues == set(range(8))
    for counts in sorted(cases):
        ssz, requests = list_header(counts)
        packed_size = sum(8 + len(request) for request in requests)
        rlp = execution_header(requests)
        yield ssz, 216 + packed_size, keccak(rlp)


def message_rows():
    lengths = [*range(145), 191, 192, 193, 255, 256, 257, 511, 512, 513]
    for length in lengths:
        message = repeat(length)
        shared = (length.to_bytes(8, "little") + message[8:])[:length]
        yield length, sha256(message).digest(), sha256(shared).digest()


def write(path):
    with path.open("w") as out:
        print("static const struct message_case messages[] = {", file=out)
        for length, separate, shared in message_rows():
            print(f"    {{{length}, {c_bytes(separate)}, {c_bytes(shared)}}},", file=out)
        print("};", file=out)
        print("static const struct caller_case callers[] = {", file=out)
        for ssz, size, expected in caller_rows():
            print(f"    {{{len(ssz)}, {size}, {c_bytes(expected)}, {c_bytes(ssz)}}},", file=out)
        print("};", file=out)


def write_reference(path):
    def lean_bytes(data):
        return "#[" + ", ".join(map(str, data)) + "]"

    with path.open("w") as out:
        out.write("""import LanternReference.Sha256At

set_option maxRecDepth 20000
set_option maxHeartbeats 0

open Lantern.Reference
open Lantern.Reference.Sha256At

def vectors : Array (Nat × Array UInt8 × Array UInt8) := #[
""")
        for count, separate, shared in message_rows():
            print(f"  ({count}, {lean_bytes(separate)}, {lean_bytes(shared)}),", file=out)
        out.write("""]
def fixture (a : Args) (p : Address) : BitVec 8 :=
  if p.toNat ≥ a.lengthAddr ∧ p.toNat < a.lengthAddr + 8 then
    BitVec.ofNat 8 (a.length / 256 ^ (p.toNat - a.lengthAddr))
  else if p.toNat ≥ a.bytes then BitVec.ofNat 8 (3 + (p.toNat - a.bytes) * 29)
  else 0#8
def main : IO Unit := do
  for (count, distinct, shared) in vectors do
    for (lengthAddr, expected) in [(16, distinct), (152, shared)] do
      let a : Args := ⟨128, 152, count, 700, lengthAddr⟩
      unless (sha256Digest (fixture a) a).data == expected do
        throw (IO.userError s!"SHA-256 mismatch for length {count}, address {lengthAddr}")
      unless u64At (fixture a) a.lengthAddr == count do
        throw (IO.userError "length fixture mismatch")
  IO.println s!"{vectors.size * 2} independent pinned EthLib SHA-256 vectors"
""")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--reference", action="store_true")
    args = parser.parse_args()
    (write_reference if args.reference else write)(args.output)
