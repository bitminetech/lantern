"""Phase0 epoch selection, variable record lengths and exact output boundaries."""
import csv
import random
import sys


def cases():
    rng = random.Random(308)
    top = 2**64 - 1
    for slots, fixed in ((8, 0x1be8), (32, 0x2901e8)):
        for i in range(256):
            slot = (0, slots-1, slots, slots+1, 2*slots, 3*slots-1, top, rng.getrandbits(64))[i % 8]
            now = slot // slots
            epoch = (now, max(0, now-1), top, now+1, max(0, now-2), now, max(0, now-1), now)[i//8 % 8]
            old, cur = (rng.choice((0, 1, 2, 7, 16, 5)) for _ in range(2))
            bits = [rng.choice((0, 1, 7, 8, 9, 64, 65, 127, 255, 2048)) for _ in range(old+cur)]
            offsets = []
            pos = fixed
            for n in bits:
                offsets.append(pos)
                pos += 168 + 8*((n+63)//64)
            valid = epoch in (now, max(0, now-1))
            selected = offsets[old:] if epoch == now else offsets[:old] if valid else []
            need = 24 + 8*len(selected)
            room = (8, need-1, need, need+8)[(i//64 + i) % 4]
            status = 3 if not valid else int(room < need)
            yield (slots, slot, epoch, old, cur, room, status, len(selected), *bits, *selected)


if __name__ == "__main__":
    with open(sys.argv[1], "w", newline="", encoding="ascii") as out:
        csv.writer(out, lineterminator="\n").writerows(cases())
