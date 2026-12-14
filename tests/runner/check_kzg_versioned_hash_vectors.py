#!/usr/bin/env python3
"""Run KZG vectors on Linux fork objects or mapped linked executable code."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import platform
import struct
import subprocess
from tempfile import TemporaryDirectory

from sys import path
path.insert(0, str(Path(__file__).resolve().parent))
from check_sha256_short_vectors import DEPENDENCIES, HERE, LINUX_LANTERN
from check_sha256_short_linked import executable_text, model_callee

FORKS = ("deneb", "electra", "fulu", "gloas")


def run_vectors(target, preset, build, temporary, vectors, accelerated):
    machine, flags = LINUX_LANTERN[target]
    directory = build / f"linux-{target}"
    profile = "-lx" if accelerated else ""
    binary = temporary / f"{target}-{preset}{profile}"
    forks = directory / preset
    deps = [directory / "deps" / f"{name}.o" for name in DEPENDENCIES]
    defines = []
    if accelerated:
        forks /= "lx"
        deps = [directory / f"liblantern-{preset}.a"]
        defines.append("-DLANTERN_KZG_LX")
    subprocess.run(
        ["clang", f"--target={machine}-linux-gnu", *flags, "-static", "-fuse-ld=lld",
         "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
         *defines, HERE / "check_kzg_versioned_hash_vectors.c",
         *(forks / f"{fork}.o" for fork in FORKS),
         directory / f"liblantern-{preset}{profile}.a",
         *deps, "-o", binary],
        check=True,
    )
    emulator = [] if machine == platform.machine() else [f"qemu-{machine}"]
    if emulator and accelerated and target == "arm64":
        emulator.extend(("-cpu", "max"))
    print(f"linux-{target} {preset}{profile}", flush=True)
    subprocess.run([*emulator, binary, vectors], check=True)


def run_mapped_vectors(report, build, temporary, vectors):
    rows = [json.loads(line) for line in report.read_text().splitlines()]
    targets = {row["target"] for row in rows}
    if len(targets) != 1:
        raise ValueError("Expected a linked executable report for one platform target")
    target, = targets
    os_name, isa = target.split("-", 1)
    machine, flags = LINUX_LANTERN[isa]
    binary = temporary / f"{target}-mapped"
    stack = [HERE / "check_kzg_versioned_hash_stack.s"] if isa == "riscv64" else []
    subprocess.run(
        ["clang", f"--target={machine}-linux-gnu", *flags, "-static", "-fuse-ld=lld",
         "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-DLANTERN_KZG_MAPPED",
         HERE / "check_kzg_versioned_hash_vectors.c", *stack, "-o", binary], check=True,
    )
    emulator = [] if machine == platform.machine() else [f"qemu-{machine}"]
    if emulator and isa == "arm64":
        emulator.extend(("-cpu", "max"))
    mapped = temporary / "linked-code"
    for row in rows:
        source = Path(row["binary"])
        if sha256(source.read_bytes()).hexdigest() != row["binary_sha256"]:
            raise ValueError(f"{source}: expected the exact binary from the linked check")
        base, text = executable_text(source, os_name, isa)
        profiles = {b["profile"] for b in row["bindings"]}
        if not profiles or profiles - {"scalar", "accelerated"}:
            raise ValueError(f"{source}: expected a scalar or accelerated profile")
        for profile in sorted(profiles):
            by_fork = {b["fork"]: b for b in row["bindings"] if b["profile"] == profile}
            if set(by_fork) != set(FORKS):
                raise ValueError(f"{source}: expected all four {profile} KZG bindings")
            # Preserve page offsets while relocating the unchanged executable bytes.
            start = min(int(b["short_sha"], 16) for b in by_fork.values()) & ~0x3fff
            crypto = model_callee(HERE.parents[1], build, target, os_name, isa, profile == "accelerated")
            end = max(int(b["crypto_sha"], 16) for b in by_fork.values()) + len(crypto)
            if not base <= start < end <= base + len(text):
                raise ValueError(f"{source}: the reachable code lies outside executable text")
            offsets = [int(by_fork[f]["caller"], 16) - start for f in FORKS]
            mapped.write_bytes(struct.pack("<5I", end - start, *offsets) + text[start - base:end - base])
            print(f"{source} {profile} mapped executable code", flush=True)
            subprocess.run([*emulator, binary, vectors, mapped], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--isa", action="append", choices=LINUX_LANTERN)
    parser.add_argument("--accelerated", action="store_true", help="Run the x86-64 and ARM64 LX paths.")
    parser.add_argument("--preset", action="append", choices=("mainnet", "minimal"))
    parser.add_argument("--build", type=Path, default=HERE.parents[1] / "build")
    parser.add_argument("--vectors", type=Path)
    parser.add_argument("--linked-report", "--riscv64-linked-report", type=Path,
                        help="Execute exact code spans from a linked executable JSONL report.")
    args = parser.parse_args()
    if args.linked_report and (args.accelerated or args.isa or args.preset):
        parser.error("--linked-report selects its own profile, ISA, and preset")
    if args.accelerated and "riscv64" in (args.isa or []):
        parser.error("RISC-V has no LX path")
    targets = args.isa or (("x86_64", "arm64") if args.accelerated else LINUX_LANTERN)
    with TemporaryDirectory(prefix="lantern-kzg-") as temp:
        temporary = Path(temp)
        vectors = args.vectors or temporary / "vectors.bin"
        if not args.vectors:
            subprocess.run(["python3", "-I", HERE.parent / "generator/kzg_versioned_hash.py", vectors],
                           check=True)
        if args.linked_report:
            run_mapped_vectors(args.linked_report, args.build, temporary, vectors)
            return
        for target in targets:
            for preset in args.preset or ("mainnet", "minimal"):
                run_vectors(target, preset, args.build, temporary, vectors, args.accelerated)


if __name__ == "__main__":
    main()
