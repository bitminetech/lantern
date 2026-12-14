#!/usr/bin/env python3
"""Build and run the direct SHA-at and Gloas block-hash vectors."""

import argparse
import hashlib
import json
from pathlib import Path
import platform
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_sha256_short_linked import executable_text
from pubkey_cache_size import DEPENDENCIES, MACHINE, TARGETS, command

ROOT = ac.ROOT
RUNNER = ROOT / "tests/runner/check_sha256_at_vectors.c"
GENERATOR = ROOT / "tests/generator/direct/sha256_at.py"


def profiles(isa):
    return ("scalar",) if isa == "riscv64" else ("scalar", "sha", "lx")


def executable(target, build, preset, profile):
    suffix = ".exe" if target.startswith("windows-") else ""
    return build / target / f"sha256-at-{preset}-{profile}{suffix}"


def test_object(directory, preset, profile):
    suffix = "-lx" if profile == "lx" else ""
    return directory / f"sha256-at-test-{preset}{suffix}.o"


def prepare(target, build):
    os, isa = target.split("-", 1)
    directory = build / target
    vectors = directory / "sha256_at_vectors.h"
    subprocess.run([sys.executable, "-I", GENERATOR, vectors], check=True)
    definitions = ("lantern_sha256_at", "lantern_compute_execution_block_hash")
    if os != "windows":
        prefix = "_" if os == "macos" else ""
        flags = []
        for name in definitions:
            alias = prefix + name.replace("lantern_", "lantern_test_", 1)
            flags.extend((f"--globalize-symbol={name}", f"--redefine-sym={name}={alias}"))
        for preset in ac.PRESETS:
            for profile in ("scalar",) if isa == "riscv64" else ("scalar", "lx"):
                source = directory / preset
                if profile == "lx":
                    source /= "lx"
                subprocess.run(["llvm-objcopy", *flags, source / "gloas.o",
                                test_object(directory, preset, profile)], check=True)
        return
    assembly = (ROOT / "asm/core" / isa / "lantern.s").read_text() + "\n"
    for name in definitions:
        alias = name.replace("lantern_", "lantern_test_", 1)
        assembly += f".globl {alias}\n.set {alias}, {name}\n"
    cpu = MACHINE[isa]
    architecture = {"x86_64": ["-march=x86-64"], "arm64": ["-march=armv8-a"],
                    "riscv64": ["-march=rv64gc", "-mabi=lp64d"]}[isa]
    core = [ROOT / "include", ROOT / "platform" / os, ROOT / "asm/core" / isa]
    deps = [build / "deps" / f"asm-{name}" / "include"
            for name in ("ssz", "crypto", "snappy", "libp2p", "discv5")]
    for preset in ac.PRESETS:
        ordinary = test_object(directory, preset, "scalar")
        subprocess.run(["clang", f"--target={cpu}-w64-windows-gnu", *architecture,
                        *[f"-I{p}" for p in [ROOT / "include" / preset, *core, *deps]],
                        "-Wa,-defsym,FORK=7", "-x", "assembler", "-c", "-", "-o", ordinary],
                       input=assembly, text=True, check=True)
        if isa != "riscv64":
            names = directory / preset / "lx/names.txt"
            subprocess.run(["llvm-objcopy", f"--redefine-syms={names}", ordinary,
                            test_object(directory, preset, "lx")], check=True)


def dependencies(directory, os, profile):
    if profile == "lx":
        return []
    if os == "macos":
        depfile = "deps.txt" if profile == "scalar" else "deps-sha.txt"
        return [directory / line for line in (directory / depfile).read_text().splitlines() if line]
    return [directory / "deps" / f"{'crypto-sha256x' if profile == 'sha' and dep == 'crypto-sha256' else dep}.o"
            for dep in DEPENDENCIES]


def build_runners(target, build):
    os, isa = target.split("-", 1)
    directory = build / target
    for preset in ac.PRESETS:
        for profile in profiles(isa):
            archives = [directory / f"liblantern-{preset}.a"]
            flags = ["-DLANTERN_SHA_VARIANT"] if profile != "scalar" else []
            if profile == "lx":
                archives.insert(0, directory / f"liblantern-{preset}-lx.a")
                flags.append("-DLANTERN_TEST_LX")
            extra = dependencies(directory, os, profile)
            # The LX library contains the prefixed dependencies. Keep the baseline
            # dependencies available for platform adapters in the unprefixed archive.
            if profile == "lx":
                extra = dependencies(directory, os, "scalar")
            subprocess.run([*command(target), "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
                            f"-I{ROOT / 'platform' / os}", f"-I{directory}", *flags, RUNNER,
                            RUNNER.with_name(f"abi_{isa}.s"), test_object(directory, preset, profile),
                            *archives, *extra, "-o", executable(target, build, preset, profile)],
                           check=True)


def launcher_for(os, isa):
    machine = MACHINE[isa]
    if os != "linux" or machine == platform.machine():
        return []
    return [f"qemu-{machine}", *(("-cpu", "max") if machine == "aarch64" else ())]


def run_mapped(target, build, report):
    os, isa = target.split("-", 1)
    linux = f"linux-{isa}"
    with TemporaryDirectory(prefix="lantern-sha256-at-") as tmp:
        root = Path(tmp)
        vector_header, program = root / "sha256_at_vectors.h", root / "runner"
        subprocess.run([sys.executable, "-I", GENERATOR, vector_header], check=True)
        subprocess.run([*command(linux), "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
                        f"-I{ROOT / 'platform/linux'}", f"-I{root}", "-DLANTERN_TEST_MAPPED",
                        RUNNER, RUNNER.with_name(f"abi_{isa}.s"), "-o", program], check=True)
        for line in report.read_text().splitlines():
            record = json.loads(line)
            ac.require(record["target"] == target, "unexpected target in linked report")
            product = build / target / Path(record["binary"]).name
            ac.require(hashlib.sha256(product.read_bytes()).hexdigest() == record["binary_sha256"],
                       f"{product}: executable differs from checked artifact")
            start, text = executable_text(product, os, isa)
            for binding in record["bindings"]:
                wrapper, sha = (int(binding[key], 16) for key in ("wrapper", "sha"))
                wrapper_image = bytes.fromhex(binding["wrapper_bytes"])
                callee_size = binding["sha_size"]
                ac.require(ac.chunk(text, wrapper - start, len(wrapper_image)) == wrapper_image,
                           f"{product}: wrapper differs from checked artifact")
                callee_image = ac.chunk(text, sha - start, callee_size)
                ac.require(hashlib.sha256(callee_image).hexdigest() == binding["sha_bytes_sha256"],
                           f"{product}: SHA callee differs from checked artifact")
                # Preserve relative offsets, including low address alignment, across mapping.
                base = min(wrapper, sha) & -4096
                span = root / "spans"
                span.write_bytes(struct.pack("<4Q", wrapper - base, sha - base,
                                             len(wrapper_image), callee_size) + wrapper_image + callee_image)
                print(f"{target} {product.name} {binding['namespace'] or 'core'} (mapped)", flush=True)
                subprocess.run([*launcher_for("linux", isa), program, span], check=True)


def run_runners(target, build):
    os, isa = target.split("-", 1)
    for preset in ac.PRESETS:
        for profile in profiles(isa):
            binary = executable(target, build, preset, profile)
            binary.chmod(binary.stat().st_mode | 0o100)
            print(f"{target} {preset} {profile}", flush=True)
            subprocess.run([*launcher_for(os, isa), binary], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("prepare", "build", "run", "mapped"))
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    try:
        if args.mode == "prepare":
            prepare(args.target, args.build)
        elif args.mode == "build":
            build_runners(args.target, args.build)
        elif args.mode == "mapped":
            if args.report is None:
                parser.error("mapped mode requires --report")
            run_mapped(args.target, args.build, args.report)
        else:
            run_runners(args.target, args.build)
    except (ac.ArtifactError, OSError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
