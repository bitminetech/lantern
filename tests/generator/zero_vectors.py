#!/usr/bin/env python3
"""Emit deterministic native and reference vectors for the zero leaf."""

import argparse
import random
import struct
import sys

BOUNDARIES = {0, 1, 2, 7, 8, 9, 15, 16, 17, 23, 24, 25, 31, 32, 33,
              63, 64, 65, 255, 256, 257, 511, 512, 513, 4095, 4096}
PAGE = 4096
INPUT = PAGE
OUTPUT = 4 * PAGE
IMAGE_SIZE = OUTPUT + PAGE


def cases():
    generator = random.Random(0x6C616E7465726E)
    lengths = BOUNDARIES | {generator.randrange(1, 4096) for _ in range(16)}
    return [(length, seed) for length in sorted(lengths) for seed in (0x55, 0xAA)]


def emit_c(rows):
    print("static const struct zero_case zero_cases[] = {")
    for length, seed in rows:
        print(f"    {{ {length}, 0x{seed:02x} }},")
    print("};")


def emit_reference(rows, stream):
    # The C runner's layout for a 4 KiB page. Addresses are relative to the
    # beginning of its mapping. Only the input and output pages are populated.
    # Each record has both offsets, length, status, and two flat memory images.
    stream.write(b"LANTZERO" + struct.pack("<QQ", 2 * len(rows) + 1, IMAGE_SIZE))
    for length, seed in rows:
        for at_end in (False, True):
            length_addr = INPUT + (PAGE - 8 if at_end else 0)
            dst = OUTPUT + (PAGE - ((length + 7) & ~7) if at_end else 0)
            before = bytearray(IMAGE_SIZE)
            before[INPUT:INPUT + PAGE] = b"\xc3" * PAGE
            struct.pack_into("<Q", before, length_addr, length)
            before[OUTPUT:OUTPUT + PAGE] = bytes((seed + 31 * j) & 0xFF for j in range(PAGE))
            after = before.copy()
            after[dst:dst + length] = bytes(length)
            stream.write(struct.pack("<QQQQ", length_addr, dst, length, 0))
            stream.write(before)
            stream.write(after)

    # The last native call points both arguments at the read-only zero word.
    alias = INPUT + PAGE - 8
    struct.pack_into("<Q", after, alias, 0)
    stream.write(struct.pack("<QQQQ", alias, alias, 0, 0))
    stream.write(after)
    stream.write(after)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference", action="store_true", help="write concrete memory snapshots")
    args = parser.parse_args()
    rows = cases()
    if args.reference:
        emit_reference(rows, sys.stdout.buffer)
    else:
        emit_c(rows)


if __name__ == "__main__":
    main()
