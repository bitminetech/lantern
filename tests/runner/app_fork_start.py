#!/usr/bin/env python3
"""Exercise genesis and nested anchor slot extent checks in the linked App."""
import argparse
import os
from pathlib import Path
import platform
import struct
import subprocess
from tempfile import TemporaryDirectory

ARCH = {"x86_64": "x86_64", "arm64": "aarch64", "riscv64": "riscv64"}


def anchor(raw_size, count):
    # The serialized anchor begins with its nested state's ByteList header.
    # The state's slot occupies the last word of a 72-byte anchor prefix.
    slot = (2**64 - 1).to_bytes(8, "little")
    return (struct.pack("<QQQ", 24 + count, 24, count) + bytes(40) + slot + bytes(8))[:raw_size]


def replay(binary, emulator, network, data_dir, expected):
    command = [*emulator, os.fspath(binary), "--network-dir", os.fspath(network)]
    if data_dir is not None:
        command += ["--data-dir", os.fspath(data_dir)]
    result = subprocess.run(command, capture_output=True, text=True, timeout=20)
    message = result.stdout + result.stderr
    if result.returncode <= 0 or expected not in message:
        raise RuntimeError(f"expected {expected!r}, exit={result.returncode}, output={message!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=tuple("linux-" + isa for isa in ARCH))
    args = parser.parse_args()
    isa = args.target.split("-", 1)[1]
    emulator = [] if platform.machine() == ARCH[isa] else ["qemu-" + ARCH[isa]]
    for preset in ("mainnet", "minimal"):
        binary = Path("build") / args.target / ("lantern-" + preset)
        with TemporaryDirectory(prefix="lantern-app-fork-") as d:
            network = Path(d)
            (network / "config.yaml").write_bytes(Path("include", preset, "config.yaml").read_bytes())
            genesis = network / "genesis.ssz"
            for size, diagnostic in ((47, "genesis.ssz: too short"), (48, "genesis.ssz: status 56"),
                                     (49, "genesis.ssz: status 56")):
                genesis.write_bytes((bytes(40) + (2**64 - 1).to_bytes(8, "little") + bytes(1))[:size])
                replay(binary, emulator, network, None, diagnostic)
            data_dir = network / "data"
            data_dir.mkdir()
            for size, count, diagnostic in ((71, 48, "anchor.ssz: too short"),
                                            (72, 47, "anchor.ssz: too short"),
                                            (72, 48, "anchor.ssz: status 56"),
                                            (73, 48, "anchor.ssz: status 56")):
                (data_dir / "anchor.ssz").write_bytes(anchor(size, count))
                replay(binary, emulator, network, data_dir, diagnostic)
        print(f"{args.target} {preset}: genesis and nested anchor slot boundary checks passed")


if __name__ == "__main__":
    main()
