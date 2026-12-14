#!/usr/bin/env python3
"""Translate pinned eth1-tree cases to deposit-tree ABI states and expected roots."""

import argparse
import hashlib
from pathlib import Path
import struct

MAGIC = b"LANTVEC1"
ROOT_BYTES = 32
TREE_DEPTH = 32


def read_cases(path):
    data = path.read_bytes()
    if not data.startswith(MAGIC):
        raise ValueError(f"{path}: invalid vector header")
    position = len(MAGIC)

    def take(size):
        nonlocal position
        value = data[position:position + size]
        if len(value) != size:
            raise ValueError(f"{path}: truncated vector record at byte {position}")
        position += size
        return value

    def u64():
        return struct.unpack("<Q", take(8))[0]

    def blob():
        return take(u64())

    def tagged():
        tag = take(1)[0]
        if tag in (1, 9):
            return u64()
        if tag in (2, 3):
            return blob()
        if tag == 4:
            return take(1)
        if tag == 5:
            return [tagged() for _ in range(u64())]
        if tag == 6:
            return {blob(): tagged() for _ in range(u64())}
        if tag == 7:
            return None
        if tag == 8:
            return take(32)
        raise ValueError(f"{path}: unknown vector tag {tag}")

    for _ in range(u64()):
        yield blob().decode("utf-8"), tagged()
    if position != len(data):
        raise ValueError(f"{path}: unread trailing vector data")


def root_snapshots(input_path):
    """Yield 1032 bytes of ABI state followed by the 32-byte fixture result."""
    for name, parts in read_cases(input_path):
        leaves = parts[b"leaves"]
        roots = parts[b"roots"]
        if len(leaves) != len(roots) or len(leaves) % ROOT_BYTES or len(leaves) // ROOT_BYTES >= 1 << TREE_DEPTH:
            raise ValueError(f"{input_path}: invalid leaf and root lengths in {name}")
        branches = [bytes(ROOT_BYTES)] * TREE_DEPTH
        for count, offset in enumerate(range(0, len(leaves), ROOT_BYTES)):
            node = leaves[offset:offset + ROOT_BYTES]
            height = 0
            while count & (1 << height):
                node = hashlib.sha256(branches[height] + node).digest()
                height += 1
            branches[height] = node
            state = struct.pack("<Q", count + 1) + b"".join(branches)
            yield state + roots[offset:offset + ROOT_BYTES]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="pinned <preset>-phase0-eth1-tree.bin case file")
    parser.add_argument("output", type=Path, help="ABI state and expected-root records for the Lean runner")
    args = parser.parse_args()
    snapshots = list(root_snapshots(args.input))
    if not snapshots:
        parser.error(f"{args.input}: no deposit snapshots")
    args.output.write_bytes(b"".join(snapshots))
    print(f"{args.output}: wrote {len(snapshots)} snapshots")


if __name__ == "__main__":
    main()
