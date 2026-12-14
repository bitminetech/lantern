#!/usr/bin/env python3
"""Generate app fork cases from the pinned schedules and activation rules."""

import argparse
import itertools
import re
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
FORKS = ("ALTAIR", "BELLATRIX", "CAPELLA", "DENEB", "ELECTRA", "FULU", "GLOAS")
MAX_WORD = (1 << 64) - 1
SLOTS_PER_EPOCH = {"mainnet": 32, "minimal": 8}


def config_schedule(preset):
    config = (ROOT / "include" / preset / "config.yaml").read_text()
    return tuple(int(re.search(rf"^{fork}_FORK_EPOCH: (\d+)", config, re.M)[1])
                 for fork in FORKS)


def case_schedules(preset):
    # Official pinned config plus isolated activations, equal activations,
    # descending epochs and a near-max reachable activation on each fork.
    last_epoch = MAX_WORD // SLOTS_PER_EPOCH[preset]
    yield config_schedule(preset)
    yield tuple(range(1, 8))
    yield tuple(range(7, 0, -1))
    yield (MAX_WORD,) * 7
    yield (0,) * 7
    yield (3,) * 7
    yield (1, 4, 4, 5, 5, 13, 13)
    yield (MAX_WORD, 3, MAX_WORD, 2, MAX_WORD, 0, MAX_WORD)
    for fork, epoch in itertools.product(range(7), (0, 1, last_epoch, last_epoch + 1)):
        epochs = [MAX_WORD] * 7
        epochs[fork] = epoch
        yield tuple(epochs)


def cases(preset):
    slots_per_epoch = SLOTS_PER_EPOCH[preset]
    for epochs in case_schedules(preset):
        slots = {0, 1, slots_per_epoch - 1, slots_per_epoch, MAX_WORD}
        for epoch in epochs:
            first = epoch * slots_per_epoch
            slots.update(slot for slot in (first - 1, first, first + 1, first + slots_per_epoch - 1)
                         if 0 <= slot <= MAX_WORD)
        for slot in sorted(slots):
            # Compare slot with every activation's first slot, using exact integer
            # multiplication so disabled epochs and the 64-bit boundary do not wrap.
            fork = max((number for number, epoch in enumerate(epochs, 1)
                        if epoch * slots_per_epoch <= slot), default=0)
            yield slot, epochs, fork


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    rows = (f"{preset} {slot} {' '.join(map(str, epochs))} {fork}"
            for preset in SLOTS_PER_EPOCH for slot, epochs, fork in cases(preset))
    args.output.write_text("\n".join(rows) + "\n", encoding="ascii")


if __name__ == "__main__":
    main()
