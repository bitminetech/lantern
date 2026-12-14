#!/usr/bin/env python3
"""Run linked bid eligibility instruction bytes with the core ABI on Linux."""

import argparse
import hashlib
import json
from pathlib import Path
import platform
import subprocess
import tempfile


EMULATORS = {"x86_64": "x86_64", "arm64": "aarch64", "riscv64": "riscv64"}


def pack(record, binding, product):
    regions = [(binding[function], bytes.fromhex(binding[f"{function}_fetch_bytes"]))
               for function in ("caller", "callee")]
    base = min(address for address, _ in regions) & ~0xfff
    end = max(address + len(code) for address, code in regions)
    if not 0 < end - base < 0x100000:
        raise ValueError("unexpected cover-bid executable span")
    mapped = bytearray(end - base)
    for address, code in regions:
        locations = [offset + address - start for start, size, offset in record["executable_mappings"]
                     if start <= address and address + len(code) <= start + size]
        if len(locations) != 1 or product[locations[0]:locations[0] + len(code)] != code:
            raise ValueError(f"{record['binary']}: checked bytes have no matching file mapping")
        mapped[address - base:address - base + len(code)] = code
    return binding["caller"] - base, bytes(mapped)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("vectors", type=Path, help="directory containing the compiled Linux vectors")
    parser.add_argument("reports", nargs="+", type=Path)
    args = parser.parse_args()
    cases = {}
    checked = 0
    for report in args.reports:
        for row in report.read_text().splitlines():
            record = json.loads(row)
            data = Path(record["binary"]).read_bytes()
            if hashlib.sha256(data).hexdigest() != record["sha256"]:
                raise ValueError(f"{record['binary']}: changed since the linked check")
            isa = record["target"].split("-", 1)[1]
            for binding in record["bindings"]:
                entry, code = pack(record, binding, data)
                key = (isa, record["preset"], entry, code)
                cases[key] = cases.get(key, 0) + 1
                checked += 1
    if not cases:
        raise ValueError("no checked artifacts")
    with tempfile.TemporaryDirectory(prefix="cover-bid-text-", dir=args.vectors) as work:
        path = Path(work) / "text.bin"
        for (isa, preset, entry, code), count in cases.items():
            path.write_bytes(code)
            machine = EMULATORS[isa]
            emulator = [] if machine == platform.machine() else [f"qemu-{machine}"]
            runner = args.vectors / f"linux-{isa}" / preset
            subprocess.run([*emulator, runner, path, str(entry)], check=True)
            print(f"{isa} {preset}: {count} linked placements with these mapped bytes", flush=True)
    print(f"{len(cases)} mapped executable profiles cover {checked} linked placements")


if __name__ == "__main__":
    main()
