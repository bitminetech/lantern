"""Enumerate the node table, small invalid indices and every higher index bit."""
from pathlib import Path
import re
import sys


def table():
    src = (Path(__file__).resolve().parents[2] / "include/reqresp_protocols.inc").read_text()
    names = re.findall(r'reqresp_name_(\d+):\s+\.ascii\s+"([a-z_]+)"', src)
    rows = re.findall(r"\.quad\s+reqresp_name_(\d+) - reqresp_name_bytes, (\d+) \+ 256 \* (0x[0-9a-f]+)", src)
    methods = [
        "status",
        "goodbye",
        "beacon_blocks_by_range",
        "beacon_blocks_by_root",
        "ping",
        "metadata",
        "blob_sidecars_by_range",
        "blob_sidecars_by_root",
        "data_column_sidecars_by_range",
        "data_column_sidecars_by_root",
        "beacon_blocks_by_head",
        "light_client_bootstrap",
        "light_client_updates_by_range",
        "light_client_finality_update",
        "light_client_optimistic_update",
        "execution_payload_envelopes_by_range",
        "execution_payload_envelopes_by_root",
    ]
    if len(names) != len(methods) or len(rows) != len(methods):
        raise ValueError("unexpected node protocol count")
    for method, ((tag, name), (index, size, bits), expected) in enumerate(zip(names, rows, methods), 1):
        if int(tag) != method or int(index) != method or len(name) != int(size) or expected != name:
            raise ValueError(f"unexpected method {method}")
        for version in range(1, 8):
            if int(bits, 16) & (1 << version):
                yield method, version


if __name__ == "__main__":
    entries = list(table())
    cases = list(range(4096)) + [(1 << bit) | i for bit in range(12, 64) for i in range(23)]
    cases.append((1 << 64) - 1)
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for i in cases:
            print(i, *(entries[i] if i < len(entries) else (0, 0)), sep=",", file=out)
