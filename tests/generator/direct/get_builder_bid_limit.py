#!/usr/bin/env python3
"""Generate direct Gloas bid-limit fixtures outside the tracked source tree."""

import argparse
import json
from pathlib import Path

ETHER = 10**9
MAX_U64 = 2**64 - 1
LAYOUTS = {
    "mainnet": (3135296, 2737400, 2742032, 2738448, 64),
    "minimal": (14664, 10616, 11544, 10648, 16),
}


def vector(name, balances, index=0, withdrawals=(), payments=()):
    pending = sum(amount for builder, amount in (*withdrawals, *payments) if builder == index)
    status, limit = (4, 0) if pending > MAX_U64 else (0, max(0, balances[index] - pending) // ETHER)
    return dict(name=name, balances=balances, index=index, withdrawals=withdrawals,
                payments=payments, status=status, limit=limit)


def cases():
    e, m = ETHER, MAX_U64
    return [
        vector("zero balance and no debt", [0]),
        vector("below one ether", [e - 1]),
        vector("exactly one ether", [e]),
        vector("truncates fractional ether", [20 * e - 1]),
        vector("positive balance below debt", [e], withdrawals=[(0, e + 1)]),
        vector("balance equals debt", [e], withdrawals=[(0, e)]),
        vector("just below threshold after debt", [2 * e - 1], payments=[(0, e)]),
        vector("exact threshold after debt", [2 * e], payments=[(0, e)]),
        vector("just above threshold after debt", [2 * e + 1], withdrawals=[(0, e)]),
        vector("maximum unsigned balance", [m]),
        vector("saturates against maximum pending balance", [e], payments=[(0, m)]),
        vector("pending balance reaches maximum", [m], withdrawals=[(0, m - 1)], payments=[(0, 1)]),
        vector("second builder and unrelated debt", [0, 4 * e + 1], 1,
               [(0, m), (1, 1), (0, m)], [(0, m), (1, e)]),
        vector("matching debt from both lists", [10 * e, 0], 0,
               [(0, 2 * e), (1, m), (0, e)], [(0, e), (0, 2 * e)]),
        vector("withdrawal overflow before later lists", [m],
               withdrawals=[(0, m), (0, 1), (0, m)], payments=[(0, m)]),
        vector("payment-only overflow", [m], payments=[(0, m), (0, 1)]),
        vector("overflow crossing lists", [0, 2 * e], 1, [(1, m)], [(0, m), (1, 1)]),
        vector("ignore maximum indices in pending entries", [2 * e, m], 1, [(m, m)], [(m, m), (m, m)]),
    ]


def c_nat(value):
    return f"UINT64_C({value})"


def c_array(values, size, fill):
    return "{" + ", ".join([*values, *([fill] * (size - len(values)))]) + "}"


def c_row(v):
    def pairs(items, capacity):
        return c_array([c_array([c_nat(index), c_nat(amount)], 2, "0")
                        for index, amount in items], capacity, "{0, 0}")

    return "    {" + ", ".join([
        json.dumps(v["name"]), c_nat(v["index"]), str(len(v["balances"])),
        str(len(v["withdrawals"])), str(len(v["payments"])), str(v["status"]),
        c_nat(v["limit"]), c_array(list(map(c_nat, v["balances"])), 2, "0"),
        pairs(v["withdrawals"], 3), pairs(v["payments"], 2),
    ]) + "},\n"


def render(path, preset, rows):
    names = ("FIXED_STATE_BYTES", "BUILDERS_HEADER", "WITHDRAWALS_HEADER", "PAYMENTS_OFFSET", "PAYMENTS_COUNT")
    values = LAYOUTS[preset]
    if len(names) != len(values):
        raise ValueError(f"wrong number of layout fields for {preset}")
    layout = "".join(f"#define {name} {val}\n" for name, val in zip(names, values))
    path.write_text("/* Checked against pinned EthLib.Consensus.getBuilderBidLimit. */\n"
                    + layout + "static const struct bid_vector vectors[] = {\n"
                    + "".join(map(c_row, rows)) + "};\n", encoding="ascii")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    rows = cases()
    args.directory.mkdir(parents=True, exist_ok=True)
    (args.directory / "cases.json").write_text(json.dumps(rows), encoding="ascii")
    for preset in LAYOUTS:
        out = args.directory / preset
        out.mkdir(exist_ok=True)
        render(out / "get_builder_bid_limit_vectors.h", preset, rows)


if __name__ == "__main__":
    main()
