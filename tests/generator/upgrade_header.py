"""Generate independent Capella and Deneb payload-header upgrades."""
import csv
import random
import sys


def words(data):
    assert len(data) % 8 == 0
    return [int.from_bytes(data[j:j+8], "little") for j in range(0, len(data), 8)]


def generate():
    rng = random.Random(0xB4919C)
    for fork, old, new in ((0, 560, 592), (1, 592, 608)):
        for pattern in range(16):
            for count in range(33):
                before = bytearray([pattern * 255] * old if pattern < 2 else rng.randbytes(old))
                gap = 8 * (pattern % 5)
                before[0:8] = (old + gap + (count + 7) // 8 * 8).to_bytes(8, "little")
                before[448:456] = (old + gap).to_bytes(8, "little")
                before[456:464] = count.to_bytes(8, "little")
                tail = rng.randbytes(count).ljust(32, b"\0")
                after = bytearray(new)
                after[:old] = before
                after[:8] = (new + (count + 7) // 8 * 8).to_bytes(8, "little")
                after[412:416] = bytes(4)
                after[448:456] = new.to_bytes(8, "little")
                yield [fork, pattern * 17, 0, *words(before), *words(tail), *words(after + tail)]


if __name__ == "__main__":
    with open(sys.argv[1], "w", newline="") as stream:
        csv.writer(stream, lineterminator="\n").writerows(generate())
