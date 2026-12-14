"""Generate the shared Bellatrix all-zero leaf and caller vectors."""

import argparse
from pathlib import Path
import struct
import sys


LENGTHS = (0, 1, 7, 8, 9, 15, 16, 31, 32, 33, 64, 404, 511, 512, 513, 4096)
WIDTHS = (32, 20, 32, 32, 256, 32, 8, 8, 8, 8, 0, 32, 32, 32)
PAGES = (4096, 16384, 65536)
GUARD = 32


def words(*values):
    return struct.pack(f"<{len(values)}Q", *values)


def caller_cases():
    # Each record carries the mutations, three results, three variable counts,
    # and the byte spans seen by the helper in the two packed values.
    def record(field, kind, end, complete, block):
        header = bytearray(sum(WIDTHS))
        payload = bytearray(sum(WIDTHS[:-1]))
        if kind in (1, 2, 3):
            offset = sum(WIDTHS[:field]) + (WIDTHS[field] - 1 if end else 0)
            if kind in (1, 3):
                header[offset] = 0x80
            if kind in (2, 3):
                payload[offset] = 0x81
        return (words(kind == 4, complete, block, complete or block,
                      kind == 7, kind == 5, kind == 6), header, payload)

    yield record(0, 0, 0, 0, 0)
    for index, width in enumerate(WIDTHS):
        if width == 0:
            continue
        for end in (0, 1):
            yield record(index, 1, end, 1, 0)
            if index != len(WIDTHS) - 1:
                yield record(index, 2, end, 0, 1)
                yield record(index, 3, end, 1, 0)
    yield record(0, 4, 0, 0, 0)  # Padding after prev_randao.
    yield record(0, 5, 0, 0, 1)  # One zero extra-data byte in the payload.
    yield record(0, 6, 0, 0, 1)  # One empty transaction in the payload.
    yield record(0, 7, 0, 1, 0)  # One zero extra-data byte in the header.


def leaf_cases(page):
    # One real input page and its one-past guard address, a separate count
    # word, and the output word with its two full stack red zones.
    count_word = page + 8
    output_region = count_word + 8
    output_word = output_region + GUARD
    input_page = bytearray(page)
    step = 0

    def record(src, length, n, flag):
        nonlocal step
        paint = 0xA5 if step & 1 else 0x5A
        step += 1
        count = n if length == count_word else 0
        before = bytes(input_page) + bytes(8) + words(count) + bytes([paint]) * (2 * GUARD + 8)
        after = before[:output_word] + words(flag) + before[output_word + 8:]
        return words(src, length, output_word, n, 0), before, after

    for n in LENGTHS:
        src = page - ((n + 7) & ~7)
        for permutation in range(5 if n else 1):
            input_page[:] = bytes([0xED]) * page
            input_page[src:src + n] = bytes(n)
            if permutation == 1:
                input_page[src] = 0xFF
            if permutation == 2:
                input_page[src + n // 2] = 0x80
            if permutation == 3:
                input_page[src + n - 1] = 1
            if permutation == 4:
                input_page[src:src + n] = bytes((j * 127 + 93) % 256 for j in range(n))
            yield record(src, count_word, n, int(permutation == 0))

    input_page[:32] = words(32, 0, 0, 32)
    yield record(0, 0, 32, 0)
    yield record(0, 24, 32, 0)
    yield record(count_word, count_word, 0, 1)
    yield record(output_word, count_word, 0, 1)


def write_vectors(output, page):
    leaf = list(leaf_cases(page))
    callers = list(caller_cases())
    output.write(b"LANTALZ1" + words(page, len(leaf), len(callers)))
    for record in callers + leaf:
        for part in record:
            output.write(part)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--page-size", type=int, choices=PAGES)
    mode.add_argument("--directory", type=Path)
    args = parser.parse_args()
    if args.directory is None:
        write_vectors(sys.stdout.buffer, args.page_size)
        return
    args.directory.mkdir(parents=True, exist_ok=True)
    for page in PAGES:
        with (args.directory / f"vectors-{page}.bin").open("wb") as output:
            write_vectors(output, page)


if __name__ == "__main__":
    main()
