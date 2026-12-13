#!/usr/bin/env python3
"""Generate sizing vectors from the portable layout in docs/reference/networking.md."""

import argparse
from pathlib import Path
import random

LIMIT = 1 << 64
KEY_LIMIT = 1 << 31
STRIDES = (320, 48, 128)
STARTUP = (65536, 65536, 4096, 1 << 20, 16384)


def fixed_and_keys(keys):
    slots = 1 << max(0, (2 * keys - 1).bit_length() if keys else 0)
    return 112 + ((slots * 4 + 7) // 8) * 8 + keys * 32


def expected(keys, bits, blocks, headers, roots):
    total = fixed_and_keys(keys) + bits * 320 + blocks * 48 + headers + roots * 128
    return (4, 0) if keys >= KEY_LIMIT or total >= LIMIT else (0, total)


def vectors():
    cases = {STARTUP, tuple(value * 2 for value in STARTUP),
             (0, 0, 0, 0, 0), (0, 0, 0, 1, 0), (1, 1, 1, 3, 1)}
    for exponent in range(32):
        keys = 1 << exponent
        for k in (keys - 1, keys, keys + 1):
            if k >= 0:
                cases.add((k, 0, 0, 0, 0))
                if k < KEY_LIMIT:
                    subtotal = fixed_and_keys(k)
                    for headers in (LIMIT - subtotal - 1, LIMIT - subtotal):
                        cases.add((k, 0, 0, headers, 0))
    for keys in (0, 1, 3, KEY_LIMIT - 1, KEY_LIMIT, LIMIT - 1):
        subtotal = fixed_and_keys(keys)
        for col, stride in zip((1, 2, 4), STRIDES):
            # Trip product overflow and total overflow separately.
            for threshold in ((LIMIT - 1) // stride, (LIMIT - 1 - subtotal) // stride):
                for count in (threshold - 1, threshold, threshold + 1):
                    if 0 <= count < LIMIT:
                        row = [keys, 0, 0, 0, 0]
                        row[col] = count
                        cases.add(tuple(row))
        if keys < KEY_LIMIT:
            # Root and header order differs across ISAs. Final outcomes must agree.
            for bits, blocks, roots in ((1, 1, 1), (0, 10, 1), (10, 0, 0), (0, 0, 10)):
                limit = LIMIT - subtotal - bits * 320 - blocks * 48 - roots * 128
                for headers in (limit - 1, limit, limit + 1, LIMIT - 1):
                    cases.add((keys, bits, blocks, headers, roots))
    rng = random.Random(0x5EE2512E)
    for _ in range(256):
        keys = rng.randrange(KEY_LIMIT)
        cases.add((keys, rng.randrange(1 << 20), rng.randrange(1 << 20),
                   rng.getrandbits(64), rng.randrange(1 << 20)))
        cases.add((keys, *(rng.getrandbits(64) for _ in range(4))))
        cases.add(tuple(rng.getrandbits(64) for _ in range(5)))
    for row in sorted(cases):
        yield (*row, *expected(*row))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_text("".join(",".join(map(str, case)) + "\n" for case in vectors()))


if __name__ == "__main__":
    main()
