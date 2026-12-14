#!/usr/bin/env python3
"""Render the direct, EthLib-checked pending-balance vectors for the ABI harness."""

from pathlib import Path
import re

VECTORS = Path(__file__).resolve().parents[1] / "generator/direct/pending_builder_balance.txt"


def u64(value):
    parsed = int(value)
    if not 0 <= parsed < 2**64:
        raise ValueError(f"{value} is outside u64")
    return f"UINT64_C({parsed})"


def rows(value, fields, limit, first=None):
    entries = [entry.split(":") for entry in value.split(",")] if value else []
    if len(entries) > limit or any(len(entry) != fields for entry in entries):
        raise ValueError(f"invalid rows {value!r}")
    if first is not None:
        slots = [int(entry[0]) for entry in entries]
        if len(set(slots)) != len(slots) or any(slot not in first for slot in slots):
            raise ValueError(f"invalid payment slots {slots}")
    return entries


def render():
    print("static const struct pending_vector vectors[] = {")
    names = set()
    for line in VECTORS.read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        name, query, alias, w, p, status, balance = line.split("|")
        if not re.fullmatch(r"[a-z0-9-]+", name) or name in names:
            raise ValueError(f"invalid or repeated vector name {name!r}")
        names.add(name)
        withdrawals = rows(w, 2, 5)
        payments = rows(p, 3, 4, {0, 1, 254, 255})
        if status not in {"0", "4"} or alias not in {"0", "1"}:
            raise ValueError(f"{name}: invalid status or alias")
        if alias == "1" and (not withdrawals or int(withdrawals[0][0]) != int(query)):
            raise ValueError(f"{name}: aliased withdrawal index does not match the query")
        print(f'    {{ "{name}", {u64(query)}, {status}, {u64(balance)}, {alias},')
        for entries in (withdrawals, payments):
            initializers = ", ".join("{ " + ", ".join(map(u64, entry)) + " }" for entry in entries)
            print(f"      {len(entries)}, {{ {initializers or '{ 0 }'} }},")
        print("    },")
    if not names:
        raise ValueError("no vectors")
    print("};")


if __name__ == "__main__":
    render()
