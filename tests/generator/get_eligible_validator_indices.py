"""Deterministic registry, slot and output-capacity boundary cases."""
import csv
import random
import sys


def cases():
    rng = random.Random(307)
    top = 2**64 - 1
    for slots in (8, 32):
        for fork in range(8):
            for i in range(128):
                slot = (0, slots-1, slots, slots+1, 2*slots, 3*slots-1, top, rng.getrandbits(64))[i % 8]
                prev = max(0, slot // slots - 1)
                n = (0, 1, 2, 7, 16, 8, 3, 5)[(i//8) % 8]
                registry = []
                indices = []
                for j in range(n):
                    start = rng.choice((0, prev, prev+1, top))
                    end = rng.choice((prev, prev+1, top))
                    slashed = rng.randrange(2)
                    withdraw = rng.choice((prev, prev+1, prev+2, top))
                    registry.extend((start, end, slashed, withdraw))
                    if start <= prev < end or (slashed and prev+1 < withdraw):
                        indices.append(j)
                need = 24 + 8*n
                room = (8, need-1, need, need+8)[(i + i//8 + i//64) % 4]
                yield (slots, fork, slot, n, room, int(room < need), len(indices), *registry, *indices)


if __name__ == "__main__":
    with open(sys.argv[1], "w", newline="", encoding="ascii") as out:
        csv.writer(out, lineterminator="\n").writerows(cases())
