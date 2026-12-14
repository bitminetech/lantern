"""Peer capacity, spare rounding, partial rows, high offsets and near-full usage."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for i in range(1024):
            start = [0, 440, 1 << 47, 1 << 63][i % 4]
            span = (i // 4) * 240 + (0, 1, 232, 239)[i % 4]
            if i >= 1000:
                span = (1 << 64) - 1 - start - (i - 1000)
            slots = span // 240
            peers = (0, slots // 2, slots, slots)[i % 4]
            dialing = (0, slots - peers, 1, (1 << 64) - 1 - peers)[i % 4]
            print(start, peers, start + span, dialing, 0, slots, slots - slots // 8,
                  peers + dialing, sep=",", file=out)
