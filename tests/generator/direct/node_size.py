#!/usr/bin/env python3
"""Independent integer oracle and boundary vectors for the portable Node layout."""

import argparse
import csv
from pathlib import Path
from random import Random

FIELDS = (
    "blocks", "checkpoints", "pow_blocks", "peers", "streams", "request_bytes",
    "p2p_out", "messages", "blobs", "engine_bytes", "db_slots", "db_roots",
    "api_streams", "pool", "proposers", "eth1_blocks", "eth1_deposits", "responses",
    "response_bytes",
)
STRIDES = {
    "blocks": 248, "checkpoints": 48, "pow_blocks": 96, "peers": 240,
    "messages": 96, "blobs": 72, "api_streams": 720, "pool": 96, "proposers": 136,
    "eth1_blocks": 88, "eth1_deposits": 200 + 32 + 48, "db_slots": 104,
}
NODE_FIXED = 728 + (408 + 16 * 32 + 496 + 16 * 32) + 936 + 2032 + 8 * (4 + 64) + 16 + 88
U32 = 1 << 32
U64 = 1 << 64
MAX = U64 - 1
STREAM_FIXED = 88
RESPONSE_FIXED = 32
BYTE_LIST_FIXED = 24
DB_FIXED = 64


def aligned(n):
    return -(-n // 8) * 8


def status_and_size(amount):
    return (0, amount) if amount < U64 else (4, 0)


def oracle(room):
    roots = room["db_roots"]
    valid_roots = roots > 0 and roots & (roots - 1) == 0
    db = DB_FIXED + 8 * roots + STRIDES["db_slots"] * room["db_slots"]
    db_result = status_and_size(db) if valid_roots else (4, 0)
    if not valid_roots or room["request_bytes"] >= U32 or room["response_bytes"] >= U32:
        return 4, 0, *db_result

    counted = sum(room[field] * stride for field, stride in STRIDES.items() if field != "db_slots")
    streams = room["streams"] * aligned(STREAM_FIXED + room["request_bytes"])
    responses = room["responses"] * aligned(RESPONSE_FIXED + room["response_bytes"])
    queues = sum(aligned(BYTE_LIST_FIXED + room[field]) for field in ("p2p_out", "engine_bytes"))
    return *status_and_size(NODE_FIXED + counted + streams + responses + queues + db), *db_result


def candidates():
    yield {}
    yield dict.fromkeys(FIELDS, 1)
    yield {name: pos + 1 if name != "db_roots" else 4 for pos, name in enumerate(FIELDS)}
    for field in FIELDS:
        for value in (0, 1, 7, 8, 9, U32 - 1, U32, U32 + 1, MAX):
            yield {field: value}
    for roots_power in range(64):
        for delta in (-1, 0, 1):
            yield {"db_roots": (1 << roots_power) + delta}
    for room_field, count_field, fixed in (
        ("request_bytes", "streams", STREAM_FIXED), ("response_bytes", "responses", RESPONSE_FIXED)
    ):
        for room in (0, 1, 7, 8, 9, U32 - 8, U32 - 1):
            threshold = MAX // aligned(fixed + room)
            for count in (0, 1, threshold - 1, threshold, threshold + 1, MAX):
                yield {room_field: room, count_field: count}
    for field, stride in STRIDES.items():
        threshold = MAX // stride
        for count in (1, threshold - 1, threshold, threshold + 1, MAX):
            yield {field: count}

    # Each accumulation failure after a successful product, including both headers.
    stream_limit = MAX // STREAM_FIXED
    yield {"streams": stream_limit, "responses": 1}
    for field in STRIDES:
        if field != "db_slots":
            yield {"streams": stream_limit, field: 1}
    yield {"streams": stream_limit}
    yield {"streams": stream_limit - 1, "engine_bytes": 80}
    yield {"streams": stream_limit - 1, "db_roots": 8}
    yield {"streams": stream_limit - 1, "db_slots": 1}
    yield {"streams": stream_limit - 1}
    yield {"streams": stream_limit - 2}

    minimum = NODE_FIXED + DB_FIXED + 8 + 2 * BYTE_LIST_FIXED
    for field in ("p2p_out", "engine_bytes"):
        for n in range(U64 - 40, U64):
            yield {field: n}
        for n in range(U64 - minimum - 16, U64 - minimum + 9):
            yield {field: n}
    for roots in (1, 2, 1 << 60, 1 << 61):
        remaining = U64 - minimum - 8 * (roots - 1)
        if remaining > 0:
            for field, stride in STRIDES.items():
                threshold = (remaining - 1) // stride
                yield {"db_roots": roots, field: threshold}
                yield {"db_roots": roots, field: threshold + 1}
        yield {"db_roots": roots}

    rng = Random(0x4C414E5445524E)
    for _ in range(640):
        room = {field: rng.randrange(128) for field in FIELDS}
        room["db_roots"] = 1 << rng.randrange(0, 31)
        if rng.randrange(3):
            field = rng.choice(FIELDS)
            width = rng.randrange(1, 65)
            room[field] = rng.getrandbits(width)
        yield room


def vectors():
    for overrides in candidates():
        room = dict.fromkeys(FIELDS, 0)
        room.update(db_roots=1)
        room.update(overrides)
        yield tuple(room[name] for name in FIELDS) + oracle(room)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    rows = dict.fromkeys(vectors())
    with args.output.open("w", newline="", encoding="utf-8") as output:
        csv.writer(output, lineterminator="\n").writerows(rows)
    print(f"{len(rows)} node sizing vectors")


if __name__ == "__main__":
    main()
