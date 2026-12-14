"""Generate finalized-slot cases from pinned ETHLIB checked multiplication."""
import argparse
from pathlib import Path
import random


MAX_U64 = (1 << 64) - 1
PRESETS = {"mainnet": 32, "minimal": 8}
FORKS = range(8)


def rows(preset, slots_per_epoch):
    rng = random.Random("lantern-finalized-slot-" + preset)
    first_overflow = (1 << 64) // slots_per_epoch
    epochs = {
        0, 1, 2, 255, 256, 257, (1 << 32) - 1, 1 << 32, (1 << 32) + 1,
        first_overflow - 2, first_overflow - 1, first_overflow, first_overflow + 1,
        1 << 63, MAX_U64 - 1, MAX_U64,
    }
    for bit in range(64):
        epochs.add(1 << bit)
    for _ in range(15):
        epochs.add(rng.getrandbits(64))
        epochs.add(rng.randrange(first_overflow))
    for fork in FORKS:
        for epoch in sorted(epochs):
            product = epoch * slots_per_epoch
            overflow = product > MAX_U64
            out = MAX_U64 if overflow else product
            wire_slots = {0, 1, MAX_U64 - 1, MAX_U64, out}
            if out > 0:
                wire_slots.add(out - 1)
            if out < MAX_U64:
                wire_slots.add(out + 1)
            for wire in sorted(wire_slots):
                # Block and sidecar require strict order. Payload includes equality.
                strict = 4 if overflow else (44 if wire <= out else 0)
                payload = 4 if overflow else (44 if wire < out else 0)
                # The early sidecar prune defers arithmetic failures to its ordered check.
                prune = int(not overflow and wire <= out)
                paint = rng.getrandbits(64)
                yield (fork, epoch, paint, wire, int(overflow), out, strict, payload, prune)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    args.directory.mkdir(parents=True, exist_ok=True)
    for preset, slots_per_epoch in PRESETS.items():
        path = args.directory / ("finalized-slot-" + preset + ".csv")
        with path.open("w", encoding="ascii", newline="\n") as out:
            for row in rows(preset, slots_per_epoch):
                out.write(",".join(map(str, row)) + "\n")


if __name__ == "__main__":
    main()
