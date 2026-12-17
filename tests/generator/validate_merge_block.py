"""Bellatrix terminal hash override and terminal proof-of-work checks."""
from pathlib import Path
import sys


def rows():
    limit = (1 << 64) - 1
    high = (1 << 256) - 1
    index = 0

    def case(slot=8, epoch=1, present=1, prior=1, payload=23, override=0,
             terminal=23, parent=81, linked=81, total=128, earlier=127, threshold=128):
        nonlocal index
        body = (104, 128, 232)[index % 3]
        execution = (464, 512, 648)[index // 3 % 3]
        index += 1
        out = [slot, epoch, body, execution, present, prior]
        for value in (payload, override, terminal, parent, linked, total, earlier, threshold):
            out.extend((value >> (64*i)) & limit for i in range(4))
        for slots in (32, 8):
            if override:
                valid = slot // slots >= epoch and payload == override
            else:
                valid = (present and prior and payload == terminal and parent == linked
                         and earlier < threshold <= total)
            out.append(0 if valid else 47)
        return out

    for i in range(4):
        for j in (0, 7, 31, 63):
            bit = 1 << (64*i+j)
            for slot, epoch in ((0, 0), (7, 1), (8, 1), (31, 1), (32, 1),
                                (limit, limit//32), (limit, limit//8), (limit, limit)):
                yield case(slot, epoch, 0, 0, bit, bit)
                yield case(slot, epoch, 1, 1, bit ^ high, high)
            yield case(terminal=23 ^ bit)
            yield case(linked=81 ^ bit)
            yield case(payload=23 ^ bit)
            yield case(parent=81 ^ bit)
            for threshold in (bit, high ^ (bit-1)):
                for total in (threshold-1, threshold, min(high, threshold+1), high):
                    for earlier in (0, threshold-1, threshold, high):
                        yield case(total=total, earlier=earlier, threshold=threshold)
    for override in (0, 23, 24):
        for present in (0, 1):
            for prior in (0, 1):
                yield case(32, 1, present, prior, override=override)
    yield case(payload=0, terminal=0, linked=0, parent=0)
    yield case(total=0, earlier=0, threshold=0)
    yield case(total=high, earlier=high-1, threshold=high)
    yield case(total=high, earlier=high, threshold=0)


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for row in rows():
            print(*row, sep=",", file=out)
