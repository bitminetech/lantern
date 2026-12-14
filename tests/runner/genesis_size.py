#!/usr/bin/env python3
"""Build and run the direct and mapped Phase 0 genesis sizing ABI vectors."""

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
RUNNER = Path(__file__).resolve().with_name("check_genesis_size_vectors.c")
GENERATOR = ROOT / "tests/generator/direct/genesis_size.py"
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
            "riscv64": ["-march=rv64gc", "-mabi=lp64d", "-Wl,--no-relax"]}[isa]
    if os_name == "windows":
        return [f"/opt/llvm-mingw/bin/{machine}-w64-mingw32-clang", "-static", *arch]
    return ["clang", f"--target={machine}-linux-gnu", "-static", "-fuse-ld=lld", *arch]


def launcher(target):
    os_name, isa = target.split("-", 1)
    if os_name != "linux" or MACHINE[isa] == platform.machine():
        return []
    return [f"qemu-{MACHINE[isa]}"]


def runner_path(build, target, preset, profile):
    extension = ".exe" if target.startswith("windows-") else ""
    return build / target / f"genesis-size-{preset}-{profile}{extension}"


def compile_runner(target, output, extra):
    os_name, isa = target.split("-", 1)
    threading = ["-pthread"] if target == "linux-riscv64" else []
    subprocess.run([*command(target), *threading, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
                    f"-I{ROOT / 'platform' / os_name}", RUNNER, RUNNER.with_name(f"abi_{isa}.s"),
                    *extra, "-o", output], check=True)


def profiles(target):
    return ("scalar",) if target.endswith("-riscv64") else ("scalar", "lx")


def build_runners(build, target):
    directory = build / target
    if target.startswith("macos-"):
        deps = [directory / line for line in (directory / "deps.txt").read_text().splitlines() if line]
    else:
        deps = [directory / "deps" / f"{name}.o" for name in DEPENDENCIES]
    for preset in ac.PRESETS:
        archive = directory / f"liblantern-{preset}.a"
        for profile in profiles(target):
            flags = ["-DLANTERN_GENESIS_NATIVE"]
            archives = [archive]
            if profile == "lx":
                flags.append("-DLANTERN_GENESIS_LX")
                archives.insert(0, directory / f"liblantern-{preset}-lx.a")
            compile_runner(target, runner_path(build, target, preset, profile),
                           [*flags, *archives, *deps])


def generate_vectors(out, preset):
    vectors = out / f"genesis-size-{preset}.csv"
    subprocess.run([sys.executable, "-I", GENERATOR, preset, vectors], check=True)
    return vectors


def run_native(build, target):
    with TemporaryDirectory(prefix="lantern-genesis-size-") as tmp:
        for preset in ac.PRESETS:
            vectors = generate_vectors(Path(tmp), preset)
            for profile in profiles(target):
                executable = runner_path(build, target, preset, profile)
                executable.chmod(executable.stat().st_mode | 0o100)
                print(f"{target} {preset} {profile} (direct)", flush=True)
                subprocess.run([*launcher(target), executable, preset, vectors], check=True)


def run_mapped(report, bodies):
    os_name = "macos" if sys.platform == "darwin" else "linux"
    with TemporaryDirectory(prefix="lantern-genesis-size-mapped-") as tmp:
        out = Path(tmp)
        vectors = {preset: generate_vectors(out, preset) for preset in ac.PRESETS}
        compiled = {}
        for line in report.read_text().splitlines():
            record = json.loads(line)
            if "fork" in record:
                continue
            isa = record["target"].split("-", 1)[1]
            target = f"{os_name}-{isa}"
            if isa not in compiled:
                executable = out / target
                compile_runner(target, executable, [])
                compiled[isa] = executable
            for binding in record["bindings"]:
                body = bodies / f"{binding['body']}.bin"
                actual = body.read_bytes()
                if (len(actual) != binding["fetch_size"] or
                        hashlib.sha256(actual).hexdigest() != binding["fetch_sha256"] or
                        hashlib.sha256(actual[:binding["size"]]).hexdigest() != binding["sha256"]):
                    raise RuntimeError(f"{body}: sizing span differs from checked executable bytes")
                print(f"{binding['body']} (mapped from {binding['entry']})", flush=True)
                subprocess.run([*launcher(target), compiled[isa], body, vectors[record['preset']],
                                binding['entry']], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    sub = parser.add_subparsers(dest="action", required=True)
    for name in ("build", "run"):
        p = sub.add_parser(name)
        p.add_argument("target", choices=TARGETS)
    mapped = sub.add_parser("mapped")
    mapped.add_argument("report", type=Path)
    mapped.add_argument("bodies", type=Path)
    args = parser.parse_args()
    if args.action == "mapped":
        run_mapped(args.report, args.bodies)
    else:
        action = build_runners if args.action == "build" else run_native
        action(args.build.resolve(), args.target)


if __name__ == "__main__":
    main()
