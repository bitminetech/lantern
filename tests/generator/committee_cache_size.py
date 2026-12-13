#!/usr/bin/env python3
"""Vectors from the CommitteeCache layout and EthLib's pinned mainnet/minimal presets."""

import argparse
from pathlib import Path

MAX_U64 = 2**64 - 1
PRESETS = {"mainnet": (32, 64), "minimal": (8, 4)}
REGISTRY_LIMIT = 2**40


def layout_size(preset, validators):
    slots, committees = PRESETS[preset]
    entries = 4 * (128 + 24 + 8 * validators)
    key_sums = 4 * slots * committees * 152
    return 24 + entries + key_sums


def vectors(preset):
    boundary = (MAX_U64 - layout_size(preset, 0)) // 32
    counts = {0, 1, 2, 4096, REGISTRY_LIMIT - 1, REGISTRY_LIMIT, REGISTRY_LIMIT + 1,
              boundary - 2, boundary - 1, boundary, boundary + 1, boundary + 2,
              2**59 - 1, 2**59, 2**63 - 1, 2**63, MAX_U64 - 1, MAX_U64}
    for count in sorted(counts):
        size = layout_size(preset, count)
        yield (count, 0, size) if size <= MAX_U64 else (count, 4, 0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("preset", choices=PRESETS)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_text("".join(f"{n},{status},{size}\n" for n, status, size in vectors(args.preset)))


if __name__ == "__main__":
    main()
