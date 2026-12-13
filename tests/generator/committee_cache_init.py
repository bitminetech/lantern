#!/usr/bin/env python3
"""CommitteeCache initialization vectors from the layout and pinned EthLib presets."""

import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from committee_cache_size import MAX_U64, PRESETS, REGISTRY_LIMIT, layout_size


def vectors(preset):
    boundary = (MAX_U64 - layout_size(preset, 0)) // 32
    for count in (0, 1, 2, 4096):
        needed = layout_size(preset, count)
        for extent in (8, 16, 24, needed - 8, needed - 1, needed, needed + 1, needed + 64):
            yield count, extent

    for count in (REGISTRY_LIMIT - 1, REGISTRY_LIMIT, REGISTRY_LIMIT + 1,
                  boundary - 1, boundary, boundary + 1, boundary + 2, 2**59,
                  2**61, 2**63 - 1, 2**63, MAX_U64 - 1, MAX_U64):
        yield count, 8

    # Modular arithmetic made some overflow inputs look as though a small mapping fit.
    for count in (2**59, 2**61, 2**63):
        yield count, layout_size(preset, 0)


def expected(preset, count, extent):
    needed = layout_size(preset, count)
    if needed > MAX_U64:
        return 4, (0,) * 4
    if extent < needed:
        return 1, (0,) * 4
    stride = 128 + 24 + 8 * count
    return 0, tuple(24 + index * stride for index in range(4))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("preset", choices=PRESETS)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    rows = []
    for count, extent in vectors(args.preset):
        status, offsets = expected(args.preset, count, extent)
        rows.append(",".join(map(str, (count, extent, status, *offsets))))
    args.output.write_text("\n".join(rows) + "\n")


if __name__ == "__main__":
    main()
