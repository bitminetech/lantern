#!/usr/bin/env python3
"""Generate the shared guarded IndexList initializer cases."""

import argparse
import struct
import sys

LIMIT = 2**40
HEADER = 24
COUNTS = (0, 1, 2, 3, 7, 8, 9, 15, 16, 17, 31, 32, 33, 255, 256, 257, 508, 509,
          LIMIT - 1, LIMIT, LIMIT + 1, 2**61 - 3, 2**61, 2**64 - 1)


def expected_status(count, extent):
    if count > LIMIT:
        return 70
    if extent < HEADER + 8 * count:
        return 1
    return 0


def cases():
    for count in COUNTS:
        exact = HEADER + 8 * count
        extents = {8, 9, 16, 23, 24, 25, 31, 32, 4096}
        extents.update(extent for extent in (exact - 1, exact, exact + 1, exact + 7, exact + 8)
                       if 8 <= extent <= 4096)
        for extent in sorted(extents):
            yield count, extent, expected_status(count, extent)


def c_header(rows):
    print("static const struct vector cases[] = {")
    for count, extent, status in rows:
        print(f"    {{ UINT64_C({count}), {extent}, {status} }},")
    print("};")


def painted_page(page, stride, seed):
    pattern = bytes((stride * j + seed) & 255 for j in range(256))
    return bytearray(pattern * (page // 256))


def reference_vectors(rows, page, out):
    # Reproduce execute_cases in tests/runner/zero_deltas.c, with the two
    # data pages relocated side by side. Include their entire pre/post images.
    out.write(struct.pack("<8sQQ", b"LANTDLTA", 2 * len(rows), page))
    for i, (count, extent, status) in enumerate(rows):
        for position in range(2):
            count_ptr = page - 8 if position else 0
            start = page - ((extent + 7) & ~7) if position else 0
            inp = painted_page(page, 17, i + position)
            before = painted_page(page, 31, i + position)
            struct.pack_into("<Q", inp, count_ptr, count)
            struct.pack_into("<Q", before, start, extent)
            after = before.copy()
            if status == 0:
                struct.pack_into("<QQ", after, start + 8, HEADER, count)
                after[start + HEADER:start + HEADER + 8 * count] = bytes(8 * count)
            out.write(struct.pack("<QQQQ", count_ptr, page + start, extent, status))
            out.write(inp)
            out.write(before)
            out.write(inp)
            out.write(after)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference", action="store_true", help="emit binary Lean replay vectors")
    parser.add_argument("--page-size", type=int, choices=(4096, 8192, 16384, 32768, 65536),
                        help="guarded runner page size for reference vectors (default: 4096)")
    args = parser.parse_args()
    rows = list(cases())
    if args.reference:
        reference_vectors(rows, args.page_size or 4096, sys.stdout.buffer)
    elif args.page_size is not None:
        parser.error("--page-size requires --reference")
    else:
        c_header(rows)


if __name__ == "__main__":
    main()
