#!/usr/bin/env python3
"""Emit deterministic extent and initial-memory vectors for the zero leaf."""
import random

BOUNDARIES = {0, 1, 2, 7, 8, 9, 15, 16, 17, 23, 24, 25, 31, 32, 33,
              63, 64, 65, 255, 256, 257, 511, 512, 513, 4095, 4096}


def main():
    generator = random.Random(0x6C616E7465726E)
    print("static const struct zero_case zero_cases[] = {")
    for length in sorted(BOUNDARIES | {generator.randrange(1, 4096) for _ in range(16)}):
        for seed in (0x55, 0xAA):
            print(f"    {{ {length}, 0x{seed:02x} }},")
    print("};")


if __name__ == "__main__":
    main()
