"""Generate app Store time-view vectors using the pinned checked arithmetic."""
import argparse
from pathlib import Path
import random
import struct


MAX_U64 = (1 << 64) - 1
VIEW_SIZE = 416
DURATION_OFFSET = 408
PRESET_DURATION = {"mainnet": 12000, "minimal": 6000}
FORK_COUNT = 8
HEADER = struct.Struct("<8sII")
RESULT = struct.Struct("<BB6xQQQ")


def cases(duration):
    return [
        (0, 0, 0), (0, 1, 0), (1, 0, 0), (0, 0, 1),
        (0, MAX_U64, 1), (MAX_U64, MAX_U64, 0),
        (MAX_U64, MAX_U64, 1), (MAX_U64 - 1, MAX_U64, duration),
        (MAX_U64, 0, 1), (MAX_U64, 0, 2), (MAX_U64, 0, 3),
        (MAX_U64, 0, MAX_U64), (MAX_U64 - 1, 0, MAX_U64),
        (MAX_U64, 1, MAX_U64 - 1), (MAX_U64, MAX_U64 - 1, 2),
        (1 << 63, 0, 1), ((1 << 63) - 1, 1 << 63, 1),
        (1 << 63, (1 << 63) - 1, 1), (0, 1 << 63, MAX_U64),
        (99, 100, duration), (100, 100, duration), (101, 100, duration),
        (100 + duration - 1, 100, duration),
        (100 + duration, 100, duration),
        (100 + duration + 1, 100, duration),
        (100 + 2 * duration - 1, 100, duration),
        (100 + 2 * duration, 100, duration),
        (50001, 1, 5000), (50001, 1, 10000),
    ]


def result(time, genesis, duration):
    # ETHLIB checks subtraction before division. The app maps either of the
    # two reachable arithmetic errors to a successful zero-slot output.
    if time < genesis:
        return 1, 0
    if duration == 0:
        return 2, 0
    return 0, (time - genesis) // duration


def generate(preset, directory):
    rng = random.Random("lantern-app-store-slot-" + preset)
    rows = []
    for fork in range(FORK_COUNT):
        inputs = cases(PRESET_DURATION[preset])
        for index in range(8):
            time = rng.getrandbits(64)
            genesis = rng.getrandbits(64) >> index
            duration = rng.getrandbits(64) >> (index * 7)
            inputs.append((time, genesis, duration))
        for time, genesis, duration in inputs:
            eth_result, slot = result(time, genesis, duration)
            for paint in (0, 1):
                view = bytearray(
                    (index * 181 + fork * 93 + 71) % 256 if paint else 0
                    for index in range(VIEW_SIZE)
                )
                struct.pack_into("<QQ", view, 0, time, genesis)
                struct.pack_into("<Q", view, DURATION_OFFSET, duration)
                initial_out = (0xF12A6978E43B08C5, 0x4A78F32D9BC1E650)[paint]
                rows.append(RESULT.pack(fork, eth_result, initial_out, 0, slot) + view)
    path = directory / ("app-store-slot-" + preset + ".bin")
    with path.open("wb") as output:
        output.write(HEADER.pack(b"APPSLOT1", len(rows), RESULT.size + VIEW_SIZE))
        output.writelines(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    args.directory.mkdir(parents=True, exist_ok=True)
    for preset in PRESET_DURATION:
        generate(preset, args.directory)


if __name__ == "__main__":
    main()
