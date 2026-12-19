#!/usr/bin/env python3
"""Slot, history, registry, withdrawal, attestation and scratch boundaries."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "runner"))
from check_beacon_state_copy_size_linked import FORKS, descriptor


def vector(p, f, k):
    fixed, rows = descriptor(("mainnet", "minimal")[p], FORKS[f])
    epoch, batch, sync = (8, 64, 32) if p else (32, 8192, 512)
    n = (k*3) % 11 + 1
    now, target = (batch-1, batch+epoch)
    if k < 8:
        now, target = [(0, 0), (epoch, epoch-1), (1, epoch-1), (epoch-1, epoch),
                       (batch-1, batch), (batch, batch+1), (0, 2**64-1),
                       (2**64-1, 2**64-1)][k]
    if k >= 24:
        now = 2**64 - 4*batch - 1
        target = now + (k-24)*epoch + 1
    epochs = max(0, target//epoch - now//epoch)
    batches = max(0, target//batch - now//batch)
    hist = 0 if f < 3 else 7 if f == 7 else 8
    additions = {hist: batches}
    if f >= 5:
        additions.update({i: 16*epochs for i in range(2, 7)})
    if f == 7:
        additions[12] = epoch*epochs
    sizes = [176, 208, 240] if f == 0 and k not in (1, 5, 18) else []
    pos = fixed
    ok = True
    triples = []
    current = 0
    for i, (field, width, _, _, least, _) in enumerate(rows):
        count = n if 2 <= i <= (6 if f else 3) else 0
        if i == hist or (i == 12 and f == 7):
            count = k % 5
        extra = min(512, additions.get(i, 0))
        if (i == hist and k == 8) or (i == 12 and k == 14) or (2 <= i <= 6 and k == i+7):
            extra = max(0, extra-8)
        space = max(least, (count+extra)*width)
        if not f and i == 4:
            space = sum(sizes) - (8 if k == 15 else 0)
            if epochs and space < sum(sizes):
                ok = False
        if not f and i == 5:
            current = pos
            count, space = len(sizes), sum(sizes)
        space = (space+7)//8*8
        if i in additions and space < (count+additions[i])*width:
            ok = False
        triples.extend([field, pos, count])
        pos += space
    projected = n + additions.get(2, 0)
    extra = (96+104*sync if f else 24+8*128*epoch) + (3072 if f >= 5 else 0)
    need = (1 << 20) + extra + (11 if f else 13)*(24+8*projected)
    scratch = min(2000000, need)
    if k in (16, 18):
        scratch -= 1
    if k == 17:
        scratch = 8
    floor = {19: scratch, 20: scratch+1, 21: 2**64-1, 22: scratch-1}.get(k, 0)
    ok &= scratch >= max(floor, need)
    return [p, f, k, now, target, scratch, floor, pos, len(rows), current, len(sizes),
            *triples, int(not ok), epochs if ok else 0]


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii") as output:
        for p in range(2):
            for f in range(8):
                for k in range(32):
                    print(*vector(p, f, k), sep=",", file=output)
