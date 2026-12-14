#!/usr/bin/env python3
"""Build and execute direct or linked-span cache initializer vectors."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from pubkey_cache_size import DEPENDENCIES, TARGETS, command, launcher, variants

ROOT = ac.ROOT
C_SOURCE = Path(__file__).resolve().with_name("check_pubkey_cache_init_vectors.c")
GENERATOR = ROOT / "tests/generator/direct/pubkey_cache_init.py"


def runner_path(build, target, preset, fork):
    suffix = ".exe" if target.startswith("windows-") else ""
    return build / target / f"pubkey-cache-init-{preset}-{fork}{suffix}"


def compile_runner(target, output, extra):
    os_name, isa = target.split("-", 1)
    subprocess.run([
        *command(target), "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
        f"-I{ROOT / 'platform' / os_name}", C_SOURCE, C_SOURCE.with_name(f"abi_{isa}.s"),
        *extra, "-o", output,
    ], check=True)


def build_runners(build, target, forks):
    directory = build / target
    if target.startswith("macos-"):
        deps = [directory / line for line in (directory / "deps.txt").read_text().splitlines() if line]
    else:
        deps = [directory / "deps" / f"{name}.o" for name in DEPENDENCIES]
    for preset in ac.PRESETS:
        base = directory / f"liblantern-{preset}.a"
        for fork in variants(target, forks):
            flags = [f"-DLANTERN_PUBINIT_FORK={fork.removeprefix('lx_')}"]
            archives = [base]
            if fork.startswith("lx_"):
                flags.append("-DLANTERN_PUBINIT_LX")
                archives.insert(0, directory / f"liblantern-{preset}-lx.a")
            compile_runner(target, runner_path(build, target, preset, fork), [*flags, *archives, *deps])


def generate(output):
    paths = {preset: output / f"{preset}.csv" for preset in ac.PRESETS}
    for preset, path in paths.items():
        subprocess.run([sys.executable, GENERATOR, preset, path], check=True)
    return paths


def run_native(build, target, forks):
    with TemporaryDirectory(prefix="lantern-pubkey-init-") as tmp:
        paths = generate(Path(tmp))
        for preset, vectors in paths.items():
            for fork in variants(target, forks):
                executable = runner_path(build, target, preset, fork)
                executable.chmod(executable.stat().st_mode | 0o100)
                print(f"{target} {preset} {fork} (direct)", flush=True)
                subprocess.run([*launcher(target), executable, vectors], check=True)


def run_mapped(report, bodies):
    with TemporaryDirectory(prefix="lantern-pubkey-init-mapped-") as tmp:
        output = Path(tmp)
        paths = generate(output)
        compiled = {}
        for line in report.read_text().splitlines():
            record = json.loads(line)
            linux = "linux-" + record["target"].split("-", 1)[1]
            if linux not in compiled:
                executable = output / linux
                compile_runner(linux, executable, [])
                compiled[linux] = executable
            for binding in record["bindings"]:
                path = bodies / f"{binding['body']}.bin"
                body = path.read_bytes()
                if len(body) != binding["size"] or hashlib.sha256(body).hexdigest() != binding["sha256"]:
                    raise RuntimeError(f"{path}: span differs from checked executable bytes")
                print(f"{binding['body']} (mapped at {binding['entry']})", flush=True)
                subprocess.run([*launcher(linux), compiled[linux], path, binding["entry"],
                                paths[record["preset"]]], check=True)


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
