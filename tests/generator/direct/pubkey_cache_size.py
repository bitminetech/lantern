#!/usr/bin/env python3
"""Emit direct cache-size vectors from its documented layout and pinned presets."""

import argparse
import random
from pathlib import Path

# EthLib's Consensus/Preset.lean, with the exact pin recorded in
# lean/verification-scope.json and the function documentation.
PRESETS = {"mainnet": 512, "minimal": 32}
REGISTRY_LIMIT = 1 << 40

# The PubkeyCache and SigTable requirements and pinned asm-crypto BlsKeyCache.
FIXED_FIELDS = 4 * 8
SIGNATURE_TABLE = 32 * 1024 * 1024
ENTRY = 8 + 48 + 96
U64_MAX = (1 << 64) - 1
CANARY = 0xABA79F5BE204D139


def vectors(preset):
    valid_and_indices = 8 * (1 + PRESETS[preset])
    prefix = FIXED_FIELDS + SIGNATURE_TABLE + 64 * ((valid_and_indices + 63) // 64)
    largest = (U64_MAX - prefix) // ENTRY
    mul_largest = U64_MAX // ENTRY
    app_largest = U64_MAX // 121 + 65536
    counts = {
        0, 1, 2, 31, 32, 33, 511, 512, 513, 4096, 65535, 65536, 65537,
        1_200_000, REGISTRY_LIMIT - 1, REGISTRY_LIMIT, REGISTRY_LIMIT + 1,
        app_largest - 1, app_largest, (1 << 63) - 1, 1 << 63, U64_MAX - 1, U64_MAX,
    }
    for edge in (largest, mul_largest, ((1 << 63) - prefix) // ENTRY):
        counts.update(range(edge - 4, edge + 5))

    rng = random.Random(417)
    counts.update(rng.randrange(1 << 64) for _ in range(128))
    counts.update(rng.randrange(largest + 1) for _ in range(128))
    for count in sorted(counts):
        total = prefix + ENTRY * count
        yield count, 0 if total <= U64_MAX else 4, total if total <= U64_MAX else CANARY


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("preset", choices=PRESETS)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    with args.output.open("w") as output:
        for count, status, size in vectors(args.preset):
            print(f"{count},{status},{size}", file=output)


if __name__ == "__main__":
    main()
