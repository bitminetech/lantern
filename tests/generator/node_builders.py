#!/usr/bin/env python3
"""Generate the shared Node builder input and expected-output vectors."""

import argparse
import struct
from pathlib import Path

# The portable BeaconState layout and Builder field offsets documented in docs/reference/node.md.
PRESETS = {
    "minimal": (0, (0x1BE8, 0x2858, 0x2868, 0x2888, 0x2888, 0x28E8, 0x2968, 0x3948),
                0x2978, 0x2D18),
    "mainnet": (1, (0x2901E8, 0x29C258, 0x29C268, 0x29C288, 0x29C288, 0x29C2E8,
                    0x29C4E8, 0x2FD740), 0x29C4F8, 0x29D710),
}
GLOAS = 7
STRIDE = 96
U64_MAX = 2**64 - 1


def words(*values):
    return struct.pack(f"<{len(values)}Q", *values)


def builder(index, padding):
    pubkey = bytes([index]) + bytes(47)
    version = bytes([index + 1])
    address = bytes([index + 2]) * 20
    withdrawal = U64_MAX if index % 2 else 900 + index
    return pubkey + version + address + bytes([padding]) * 3 + words(10000 + index, 0, withdrawal)


def request_filter():
    by_key = bytes([66]) + bytes(47)
    entries = (words(1, 0) + bytes(48) + words(2, 0) + by_key
               + words(1, 128) + bytes(48) + words(1, U64_MAX) + bytes(48))
    return words(24 + len(entries), 24, len(entries)) + entries


def vector(layout, fork, count, gap, paint, *, stream=False, http10=False, scratch=0, request=b""):
    _, fixed, descriptor, next_descriptor = layout
    offset = fixed[fork] + gap
    end = offset + count * STRIDE
    extent = end + 32
    initial_out = bytes([0xC0 + paint]) * 24
    state = [(0, words(extent)), (48, words(17))]
    status, final_out = 66, initial_out
    if fork == GLOAS:
        state.extend([(descriptor, words(offset, count)), (next_descriptor, words(end))])
        if count:
            padding = 0x71 if stream else 0x32 + paint
            state.append((offset, b"".join(builder(index, padding) for index in range(count))))
        status, final_out = 0, words(offset, count, STRIDE)
    header = words(fork, paint, stream, http10, scratch, extent, len(state), status, len(request))
    return (header + initial_out + final_out + request
            + b"".join(words(offset, len(data)) + data for offset, data in state))


def corpus(layout):
    rows = [
        vector(layout, fork, count, gap, paint)
        for fork in range(GLOAS + 1)
        for count, gap in ([(0, 0), (0, 24), (1, 0), (17, 72), (129, 16)]
                           if fork == GLOAS else [(0, 0)])
        for paint in range(2)
    ]
    query = request_filter()
    rows += [
        vector(layout, 6, 0, 24, 0, stream=True),
        vector(layout, GLOAS, 0, 24, 0, stream=True),
        vector(layout, GLOAS, 129, 24, 0, stream=True),
        vector(layout, GLOAS, 129, 24, 0, stream=True, request=query),
        vector(layout, GLOAS, 129, 24, 0, stream=True, request=query, http10=True),
        vector(layout, GLOAS, 129, 24, 0, stream=True, request=query, scratch=16),
        vector(layout, GLOAS, 129, 24, 0, stream=True, request=query, scratch=40),
    ]
    return b"NODEBLD1" + words(layout[0], len(rows)) + b"".join(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    output = parser.parse_args().output
    output.mkdir(parents=True, exist_ok=True)
    for name, layout in PRESETS.items():
        (output / f"node-builders-vectors-{name}.bin").write_bytes(corpus(layout))


if __name__ == "__main__":
    main()
