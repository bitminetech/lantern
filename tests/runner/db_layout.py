#!/usr/bin/env python3
"""Replay the shared layout corpus against audited executable bytes and native callers."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import db_size

ROOT = db_size.ROOT
HERE = Path(__file__).resolve().parent
GENERATOR = ROOT / "tests/generator/direct/db_layout.py"


def executable(build, target, preset, profile):
    suffix = ".exe" if target.startswith("windows-") else ""
    return build / target / f"db-layout-{preset}-{profile}{suffix}"


def compile_runner(target, out, *flags):
    platform, isa = target.split("-", 1)
    subprocess.run([*db_size.command(target), "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
                    f"-I{ROOT / 'platform' / platform}", HERE / "check_db_layout_vectors.c", HERE / f"abi_{isa}.s", *flags, "-o", out], check=True)


def build_native(build, target):
    directory = build / target
    if target.startswith("macos-"):
        deps = [directory / p for p in (directory / "deps.txt").read_text().splitlines() if p]
    else:
        deps = [directory / "deps" / f"{name}.o" for name in db_size.DEPENDENCIES]
    for preset in db_size.ac.PRESETS:
        for profile in db_size.profiles(target):
            flags = ["-DLANTERN_DB_NATIVE"]
            archives = [directory / f"liblantern-{preset}.a"]
            if profile == "lx":
                flags.append("-DLANTERN_DB_LX")
                archives.insert(0, directory / f"liblantern-{preset}-lx.a")
            compile_runner(target, executable(build, target, preset, profile), *flags, *archives, *deps)


def vectors_for(directory):
    input_csv = os.environ.get("DB_LAYOUT_VECTOR_FILE")
    if input_csv:
        return Path(input_csv)
    vectors = directory / "db-layout.csv"
    subprocess.run([sys.executable, "-I", GENERATOR, vectors], check=True)
    return vectors


def checked_body(binding, directory):
    body = directory / (binding["body"] + ".bin")
    data = body.read_bytes()
    if len(data) != binding["size"] or hashlib.sha256(data).hexdigest() != binding["sha256"]:
        raise RuntimeError(f"{body}: the body differs from the linked bytes")
    return body


def application_rows(report):
    for line in report.read_text().splitlines():
        row = json.loads(line)
        if "fork" not in row:
            yield row


def run_native(build, target, report=None, bodies=None):
    bindings = {}
    if report:
        for row in application_rows(report):
            assert row["target"] == target
            for binding in row["bindings"]:
                bindings[row["preset"], binding["profile"]] = checked_body(binding, bodies)
    with TemporaryDirectory(prefix="lantern-db-layout-") as tmp:
        vectors = vectors_for(Path(tmp))
        for preset in db_size.ac.PRESETS:
            for profile in db_size.profiles(target):
                path = executable(build, target, preset, profile)
                path.chmod(path.stat().st_mode | 0o100)
                flags = [bindings[preset, profile]] if report else []
                print(f"{target} {preset} {profile} (native links and ABI)", flush=True)
                subprocess.run([*db_size.launcher(target), path, vectors, *flags], check=True)


def run_mapped(report, bodies):
    with TemporaryDirectory(prefix="lantern-db-layout-mapped-") as tmp:
        out = Path(tmp)
        vectors = vectors_for(out)
        compiled = {}
        for row in application_rows(report):
            isa = row["target"].split("-", 1)[1]
            target = f"linux-{isa}"
            if isa not in compiled:
                exe = out / target
                compile_runner(target, exe)
                compiled[isa] = exe
            for binding in row["bindings"]:
                body = checked_body(binding, bodies)
                print(f"{binding['body']} (linked address {binding['entry']})", flush=True)
                subprocess.run([*db_size.launcher(target), compiled[isa], vectors, body], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    sub = parser.add_subparsers(dest="action", required=True)
    p = sub.add_parser("build")
    p.add_argument("target", choices=db_size.TARGETS)
    p = sub.add_parser("run")
    p.add_argument("target", choices=db_size.TARGETS)
    p.add_argument("--report", type=Path)
    p.add_argument("--bodies", type=Path)
    p = sub.add_parser("mapped")
    p.add_argument("report", type=Path)
    p.add_argument("bodies", type=Path)
    args = parser.parse_args()
    if args.action == "mapped":
        run_mapped(args.report, args.bodies)
    elif args.action == "build":
        build_native(args.build.resolve(), args.target)
    else:
        if (args.report is None) != (args.bodies is None):
            parser.error("give both --report and --bodies")
        run_native(args.build.resolve(), args.target, args.report, args.bodies)


if __name__ == "__main__":
    main()
