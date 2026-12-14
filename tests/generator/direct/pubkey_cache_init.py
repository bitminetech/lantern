#!/usr/bin/env python3
"""Generate public-key cache initialization vectors from the pinned layout."""

import argparse
from pathlib import Path
import random

# EthLib Consensus/Preset.lean and the Lantern / asm-crypto layouts pinned in
# docs/reference/block-processing.md.
SYNC_SIZE = {"mainnet": 512, "minimal": 32}
TABLE_OFFSET = 32
TABLE_BYTES = 32 * 1024 * 1024
SYNC_OFFSET = TABLE_OFFSET + TABLE_BYTES
ENTRY_BYTES = 152
U64 = 1 << 64


def vectors(preset):
    indices_bytes = 8 + 8 * SYNC_SIZE[preset]
    entries = SYNC_OFFSET + (indices_bytes + 63) // 64 * 64
    max_count = (U64 - 1 - entries) // ENTRY_BYTES
    cases = {(count, capacity) for count in (0, 1, 2, 33, 513)
             for capacity in (8, entries - 1, entries)}
    for count in (0, 1, 2, 33, 513):
        exact = entries + ENTRY_BYTES * count
        cases.update((count, exact + adjustment) for adjustment in (-8, -1, 0, 1, 8, 31))
    for count in (0, 1, 2, 4096, 1 << 40, (U64 - 1) // 121 + 65536,
                  U64 // 8, U64 // 2, U64 - 2, U64 - 1):
        cases.update((count, capacity) for capacity in (8, 9, 15, 16, 31, 32, 40))
    for edge in (max_count, (U64 - 1) // ENTRY_BYTES):
        cases.update((count, 8) for count in range(edge - 4, edge + 5))
    rng = random.Random(0x1A17E2)
    cases.update((rng.randrange(U64), 8) for _ in range(64))
    cases.update((rng.randrange(max_count), 8) for _ in range(64))

    for count, capacity in sorted(cases):
        required = entries + count * ENTRY_BYTES
        status = 4 if required >= U64 else 1 if capacity < required else 0
        # The success fields are (offset, little-endian u64 value). The actual
        # extent word remains the capacity from call entry. All other bytes
        # belong to reserved storage and retain their entry values.
        writes = [] if status else [
            (8, 128), (16, entries), (24, count), (TABLE_OFFSET, 0),
            (TABLE_OFFSET + 8, TABLE_BYTES - 16), (SYNC_OFFSET, 0),
            *((entries + i * ENTRY_BYTES, 0) for i in range(count)),
        ]
        yield count, capacity, status, writes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("preset", choices=SYNC_SIZE)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    with args.output.open("w") as output:
        for count, capacity, status, writes in vectors(args.preset):
            fields = [count, capacity, status, len(writes)]
            for offset, value in writes:
                fields.extend((offset, value))
            print(",".join(str(field) for field in fields), file=output)


if __name__ == "__main__":
    main()
