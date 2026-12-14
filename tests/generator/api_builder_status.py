#!/usr/bin/env python3
"""Generate guarded BuilderStatus inputs and independent Beacon API expectations."""

import argparse
from itertools import product
from pathlib import Path
from random import Random
from struct import pack


MAX = (1 << 64) - 1
EDGES = (0, 1, 2, (1 << 63) - 1, 1 << 63, (1 << 63) + 1, MAX - 1, MAX)


def cases():
    yield from product(EDGES, repeat=3)
    rng = Random(7732)
    for _ in range(64):
        deposit, finalized, exit_epoch = (rng.getrandbits(64) for _ in range(3))
        yield deposit, finalized, MAX
        yield deposit, deposit, MAX
        yield deposit, finalized, exit_epoch


def write_vectors(path):
    paint = Random(3551)
    rows = list(cases())
    with path.open("wb") as output:
        output.write(pack("<8sQ", b"BLDSTAT1", len(rows)))
        for deposit, finalized, exit_epoch in rows:
            # The first 80 bytes contain every remaining portable Builder field and padding.
            prefix = bytes(paint.getrandbits(8) for _ in range(80))
            # The Beacon API conditions partition these unsigned epochs.
            active = deposit < finalized and exit_epoch == MAX
            exited = exit_epoch != MAX
            expected = 2 if exited else int(active)
            output.write(prefix)
            output.write(pack("<6Q", deposit, exit_epoch, finalized, paint.getrandbits(64),
                              0, expected))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    write_vectors(args.output)


if __name__ == "__main__":
    main()
