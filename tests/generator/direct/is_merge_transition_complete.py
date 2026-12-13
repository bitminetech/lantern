#!/usr/bin/env python3
"""Generate portable Bellatrix header-emptiness ABI fixtures."""

import argparse
from dataclasses import asdict, dataclass, replace
import json
from pathlib import Path


FIELDS = (
    ("parent_hash", 8, 32), ("fee_recipient", 40, 20), ("state_root", 60, 32),
    ("receipts_root", 92, 32), ("logs_bloom", 124, 256), ("prev_randao", 380, 32),
    ("block_number", 416, 8), ("gas_limit", 424, 8), ("gas_used", 432, 8),
    ("timestamp", 440, 8), ("base_fee_per_gas", 464, 32), ("block_hash", 496, 32),
    ("transactions_root", 528, 32),
)


@dataclass(frozen=True)
class Case:
    name: str
    headerShift: int
    extraShift: int
    extraCount: int
    nestedRoom: int
    stateRoom: int
    accessibleRoom: int
    changeAt: int
    changeByte: int
    flag: int


def fixtures():
    for base in (
        Case("minimal-layout", 0, 0, 0, 0, 0, 0, 0, 0, 0),
        Case("relocated-layout", 4096, 24, 0, 32, 24, 16, 0, 0, 0),
    ):
        yield base
        for name, start, length in FIELDS:
            for position in (0, length - 1):
                yield replace(base, name=f"{base.name}-{name}-{position}",
                              changeAt=start + position, changeByte=0x80, flag=1)
        for offset in range(412, 416):
            yield replace(base, name=f"{base.name}-padding-{offset}", changeAt=offset,
                          changeByte=0xFF)
        for count in (1, 7, 8, 31, 32):
            extra = replace(base, name=f"{base.name}-extra-{count}", extraCount=count, flag=1)
            yield extra
            yield replace(extra, name=extra.name + "-last-byte", changeAt=560 + base.extraShift + count - 1,
                          changeByte=0x80)
    layout = Case("room", 16, 8, 0, 8, 8, 8, 0, 0, 0)
    for name, offset in (("gap", 560), ("nested", 568), ("state", 576), ("borrow", 584)):
        yield replace(layout, name=f"room-{name}", changeAt=offset, changeByte=0xFF)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    cases = list(fixtures())
    args.path.parent.mkdir(parents=True, exist_ok=True)
    fields = list(Case.__dataclass_fields__)[1:]
    args.path.write_text("".join(" ".join(str(getattr(case, field)) for field in fields) + "\n"
                                 for case in cases), encoding="ascii")
    if args.json:
        args.json.write_text(json.dumps([asdict(case) for case in cases]) + "\n", encoding="ascii")
    print(f"{len(cases)} layout and payload-header cases")


if __name__ == "__main__":
    main()
