"""Exercise rollover at slot and epoch boundaries on both presets."""
import random
import sys


def cases():
    rng = random.Random(2941573)
    slots = [0, 1, 2**63 - 1, 2**63, 2**64 - 2, 2**64 - 1]
    for width, period in [(32, 65536), (8, 64)]:
        for epoch in (1, period - 1, period, period + 1, 2 * period - 1, (2**64 // width) - 1):
            slots.extend(width * epoch + d for d in (-1, 0, 1, width - 1))
    slots.extend(rng.getrandbits(64) for _ in range(128 - len(slots)))
    for slot in slots:
        yield slot, (slot // 32 + 1) % 65536, (slot // 8 + 1) % 64



if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for vector in cases():
            print(*vector, sep=",", file=out)
