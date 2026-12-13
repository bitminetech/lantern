#!/usr/bin/env python3
"""Generate IndexList initializer cases from the pinned epoch reward zero array."""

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


def main():
    print("static const struct vector cases[] = {")
    for count in COUNTS:
        exact = HEADER + 8 * count
        extents = {8, 9, 16, 23, 24, 25, 31, 32, 4096}
        extents.update(extent for extent in (exact - 1, exact, exact + 1, exact + 7, exact + 8)
                       if 8 <= extent <= 4096)
        for extent in sorted(extents):
            status = expected_status(count, extent)
            print(f"    {{ UINT64_C({count}), {extent}, {status} }},")
    print("};")


if __name__ == "__main__":
    main()
