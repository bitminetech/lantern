#!/usr/bin/env python3
"""Run the checked executable bytes from each OS on a Linux host for that ISA."""

import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import platform
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_active_validator_indices_link import FORKS, executable_mappings
from check_sha256_short_vectors import DEPENDENCIES, HERE, LINUX_LANTERN


def compile_runner(build, vectors, target, preset, output):
    isa, flags = LINUX_LANTERN[target]
    directory = build / f"linux-{target}"
    define = ["-DTOTAL_ACTIVE_MINIMAL"] if preset == "minimal" else []
    subprocess.run(
        ["clang", f"--target={isa}-linux-gnu", *flags, "-static", "-fuse-ld=lld",
         "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-I", vectors,
         "-I", HERE.parents[1] / "platform/linux", "-DTOTAL_ACTIVE_MAPPED", *define,
         HERE / "total_active_balance.c", HERE / f"abi_{target}.s",
         directory / f"liblantern-{preset}.a",
         *(directory / "deps" / f"{name}.o" for name in DEPENDENCIES), "-o", output],
        check=True,
    )


def pack(records, output):
    first = records[0]
    path = Path(first["binary"])
    data = path.read_bytes()
    if any(hashlib.sha256(data).hexdigest() != r["binary_sha256"] for r in records):
        raise ValueError(f"{path}: executable changed since the linked check")
    os_name, isa = first["target"].split("-")
    entries = {row["fork"]: row["code"][0]["address"] for row in records}
    if set(entries) != set(FORKS) or len(entries) != len(records):
        raise ValueError(f"{path}: expected one record for every fork")
    spans = [span for row in records for span in row["code"]]
    start = min(span["address"] for span in spans) & ~0xfff
    end = max(span["address"] + span["fetch_bytes"] for span in spans)
    if not 0 < end - start < 0x10000000:
        raise ValueError(f"{path}: invalid executable span")
    mapped = bytearray(end - start)
    ranges = list(executable_mappings(data, os_name, isa))
    # Supply only the already-certified caller and callee bytes.
    for span in spans:
        address, size = span["address"], span["fetch_bytes"]
        offsets = [offset + address - base for base, length, offset in ranges
                   if base <= address and address + size <= base + length]
        if len(offsets) != 1:
            raise ValueError(f"{path}: code span has no unique file mapping")
        region = data[offsets[0]:offsets[0] + size]
        if len(region) != size or hashlib.sha256(region).hexdigest() != span["sha256"]:
            raise ValueError(f"{path}: code span changed since the linked check")
        mapped[address - start:address - start + size] = region
    preferred = 0x80000000 if isa == "riscv64" else 0
    output.write_bytes(struct.pack("<10Q", len(mapped), preferred, *(entries[f] - start for f in FORKS)) + mapped)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    parser.add_argument("vectors", type=Path)
    parser.add_argument("--build", type=Path, default=HERE.parents[1] / "build")
    args = parser.parse_args()
    report = json.loads(args.report.read_text())
    if report.get("passed") is not True:
        raise ValueError("expected a passing linked report")
    groups = defaultdict(list)
    for record in report["records"]:
        groups[(record["target"], record["preset"], record["profile"], record["binary"])].append(record)
    if not groups:
        raise ValueError("the linked report does not contain any compiled variants")
    with TemporaryDirectory(prefix="lantern-total-active-") as temporary:
        temp = Path(temporary)
        runners = {}
        image = temp / "text.bin"
        for (target, preset, profile, binary), records in groups.items():
            isa = target.split("-")[1]
            key = (isa, preset)
            if key not in runners:
                runner = temp / f"{isa}-{preset}"
                compile_runner(args.build, args.vectors, isa, preset, runner)
                runners[key] = runner
            pack(records, image)
            machine, _ = LINUX_LANTERN[isa]
            emulator = [] if machine == platform.machine() else [f"qemu-{machine}"]
            subprocess.run([*emulator, runners[key], image], check=True)
            print(f"{target} {preset} {profile}: passed {binary}", flush=True)
    print(f"{len(groups)} mapped executable profiles passed")


if __name__ == "__main__":
    main()
