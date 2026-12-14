#!/usr/bin/env python3
"""Build and run the direct committee cache-size ABI vectors."""

import argparse
import hashlib
import json
from pathlib import Path
import platform
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac

ROOT = ac.ROOT
RUNNER = Path(__file__).resolve().with_name("check_committee_cache_size_vectors.c")
GENERATOR = ROOT / "tests/generator/committee_cache_size.py"
DEPENDENCIES = (
    "crypto-sha256", "crypto-hmac", "crypto-bls12381", "crypto-chacha20", "crypto-aes",
    "crypto-x25519", "crypto-p256", "crypto-secp256k1", "crypto-sha512", "crypto-ed25519",
    "crypto-keccak", "ssz", "snappy", "libp2p", "quic", "discv5", "rlp",
)
MACHINE = {"x86_64": "x86_64", "arm64": "aarch64", "riscv64": "riscv64"}
TARGETS = tuple(f"{os}-{isa}" for isa, oses in ac.OSES.items() for os in oses)


def command(target):
    os_name, isa = target.split("-", 1)
    machine = MACHINE[isa]
    if os_name == "macos":
        return ["clang", "-arch", isa, "-mmacosx-version-min=11.0"]
    arch = {"x86_64": ["-march=x86-64"], "arm64": ["-march=armv8-a"],
            "riscv64": ["-march=rv64gc", "-mabi=lp64d", "-Wl,--no-relax", "-pthread"]}[isa]
    if os_name == "windows":
        return [f"/opt/llvm-mingw/bin/{machine}-w64-mingw32-clang", "-static", *arch]
    return ["clang", f"--target={machine}-linux-gnu", "-static", "-fuse-ld=lld", *arch]


def launcher(target):
    os_name, isa = target.split("-", 1)
    if os_name != "linux" or MACHINE[isa] == platform.machine():
        return []
    return [f"qemu-{MACHINE[isa]}"]


def runner_path(build, target, preset, fork):
    extension = ".exe" if target.startswith("windows-") else ""
    return build / target / f"committee-cache-size-{preset}-{fork}{extension}"


def compile_runner(target, output, extra):
    os_name, isa = target.split("-", 1)
    subprocess.run([*command(target), "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
                    f"-I{ROOT / 'platform' / os_name}", RUNNER, RUNNER.with_name(f"abi_{isa}.s"),
                    *extra, "-o", output], check=True)


def variants(target, forks):
    for fork in forks:
        yield fork
        if not target.endswith("-riscv64"):
            yield f"lx_{fork}"


def build_runners(build, target, forks):
    directory = build / target
    if target.startswith("macos-"):
        deps = [directory / line for line in (directory / "deps.txt").read_text().splitlines() if line]
    else:
        deps = [directory / "deps" / f"{name}.o" for name in DEPENDENCIES]
    for preset in ac.PRESETS:
        archive = directory / f"liblantern-{preset}.a"
        for fork in variants(target, forks):
            archives = [archive]
            flags = [f"-DLANTERN_COMMITTEE_FORK={fork.removeprefix('lx_')}"]
            if fork.startswith("lx_"):
                flags.append("-DLANTERN_COMMITTEE_LX")
                archives.insert(0, directory / f"liblantern-{preset}-lx.a")
            compile_runner(target, runner_path(build, target, preset, fork),
                           [*flags, *archives, *deps])


def generate_vectors(out, preset):
    vectors = out / f"{preset}.csv"
    subprocess.run([sys.executable, GENERATOR, preset, vectors], check=True)
    return vectors


def run_native(build, target, forks):
    with TemporaryDirectory(prefix="lantern-committee-size-") as tmp:
        for preset in ac.PRESETS:
            vectors = generate_vectors(Path(tmp), preset)
            for fork in variants(target, forks):
                executable = runner_path(build, target, preset, fork)
                executable.chmod(executable.stat().st_mode | 0o100)
                print(f"{target} {preset} {fork} (direct)", flush=True)
                subprocess.run([*launcher(target), runner_path(build, target, preset, fork), vectors], check=True)


def run_mapped(report, bodies):
    with TemporaryDirectory(prefix="lantern-committee-size-mapped-") as tmp:
        out = Path(tmp)
        vectors = {p: generate_vectors(out, p) for p in ac.PRESETS}
        compiled = {}
        for line in report.read_text().splitlines():
            record = json.loads(line)
            target = record["target"]
            isa = target.split("-", 1)[1]
            linux = f"linux-{isa}"
            if isa not in compiled:
                executable = out / linux
                compile_runner(linux, executable, [])
                compiled[isa] = executable
            for binding in record["bindings"]:
                body = bodies / f"{binding['body']}.bin"
                actual = body.read_bytes()
                if len(actual) != binding["size"] or hashlib.sha256(actual).hexdigest() != binding["sha256"]:
                    raise RuntimeError(f"{body}: sizing span differs from checked executable bytes")
                print(f"{binding['body']} (mapped from {binding['entry']})", flush=True)
                subprocess.run([*launcher(linux), compiled[isa], body, vectors[record["preset"]]], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    sub = parser.add_subparsers(dest="action", required=True)
    for name in ("build", "run"):
        p = sub.add_parser(name)
        p.add_argument("target", choices=TARGETS)
        p.add_argument("--fork", choices=ac.FORKS, action="append")
    mapped = sub.add_parser("mapped")
    mapped.add_argument("report", type=Path)
    mapped.add_argument("bodies", type=Path)
    args = parser.parse_args()
    if args.action == "mapped":
        run_mapped(args.report, args.bodies)
    else:
        action = build_runners if args.action == "build" else run_native
        action(args.build.resolve(), args.target, args.fork or ac.FORKS)


if __name__ == "__main__":
    main()
