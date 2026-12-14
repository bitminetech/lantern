"""Request caps at fork switches, stream boundaries and the u64 product boundary."""
import sys
from pathlib import Path


def rows():
    maximum = 2**64 - 1
    max_slots = (maximum - 88) // 8
    limits = [(6, 9), (9, 6), (0, maximum), (maximum, 0), (1, 1)]
    for shift in (52, 53, 54, 56, 57, 58, 63):
        for delta in (-1, 0, 1):
            limits.append(((1 << shift) + delta, (1 << shift) - delta))
    for fork in range(8):
        for deneb, electra in limits:
            blocks = 1024 if fork < 4 else 128
            blobs = 128 * (deneb if fork < 5 else electra)
            capacities = {0, 1, 2, max_slots, max_slots - 1}
            for cap in (127, 128, 1024, 768, 1152, blocks, blobs):
                capacities.update(cap + delta for delta in (-1, 0, 1) if 0 <= cap + delta <= max_slots)
            for slots in sorted(capacities):
                yield (88 + 8 * slots, fork, deneb, electra, 0, min(slots, blocks), min(slots, blobs))


if __name__ == "__main__":
    Path(sys.argv[1]).write_text("".join(",".join(map(str, row)) + "\n" for row in rows()), encoding="ascii")
