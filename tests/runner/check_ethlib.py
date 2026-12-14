#!/usr/bin/env python3
"""Verify vendored EthLib, ISA model imports, and pinned Lean dependencies."""

import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

ETHLIB_PIN = "1db5572e8a2fe0b0404741f619511cb9f2a496ef"
ROOT = Path(__file__).resolve().parents[2]


def check_locked_tree(root_dir, lock_path, expected_commit=None):
    if not lock_path.exists():
        return [f"missing lockfile: {lock_path.relative_to(ROOT)}"]
    lock = json.loads(lock_path.read_text(encoding="utf-8"))
    commit = lock.get("commit", "")
    if not re.fullmatch(r"[0-9a-f]{40}", commit):
        return [f"{lock_path.name}: invalid commit pin {commit!r}"]
    if expected_commit and commit != expected_commit:
        return [f"{lock_path.name}: expected commit {expected_commit}, got {commit}"]
    if not root_dir.exists():
        return [f"missing directory: {root_dir.relative_to(ROOT)}"]
    entries = list(root_dir.rglob("*"))
    if root_dir.is_symlink() or any(entry.is_symlink() for entry in entries):
        return [f"unexpected symlink in {root_dir.relative_to(ROOT)}"]
    expected = lock.get("sha256", {})
    actual = {
        entry.relative_to(root_dir).as_posix(): entry
        for entry in entries
        if entry.is_file()
    }
    missing = sorted(expected.keys() - actual.keys())
    extra = sorted(actual.keys() - expected.keys())
    changed = sorted(
        name
        for name in expected.keys() & actual.keys()
        if hashlib.sha256(actual[name].read_bytes()).hexdigest() != expected[name]
    )
    problems = []
    for label, names in (("missing", missing), ("unregistered", extra), ("changed", changed)):
        for name in names:
            problems.append(f"{root_dir.relative_to(ROOT)}: {label}: {name}")
    return problems


def check_manifest(root, verify_packages=True):
    problems = []
    manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    pkg_dir = root / manifest.get("packagesDir", ".lake/packages")
    for pkg in manifest.get("packages", []):
        name = pkg["name"].strip("«»")
        rev = pkg.get("rev", "")
        if pkg.get("type") != "git" or not re.fullmatch(r"[0-9a-f]{40}", rev):
            problems.append(f"lake-manifest.json: {name} must have an exact 40-hex git rev")
            continue
        if verify_packages and pkg_dir.exists():
            d = pkg_dir / name
            if not d.exists():
                problems.append(f"missing package directory: {d}")
                continue
            try:
                head = subprocess.check_output(["git", "-C", str(d), "rev-parse", "HEAD"], text=True).strip()
                if head != rev:
                    problems.append(f"{name}: checked-out rev {head} != pinned {rev}")
                dirty = subprocess.check_output(
                    ["git", "-C", str(d), "status", "--porcelain", "--untracked-files=all"], text=True
                ).strip()
                if dirty:
                    problems.append(f"{name}: package checkout has modifications")
            except subprocess.CalledProcessError as exc:
                problems.append(f"{name}: git check failed: {exc}")
    return problems


def check_external_deps(root):
    problems = []
    scope = json.loads((root / "lean/verification-scope.json").read_text(encoding="utf-8"))
    deps_sh = (root / "platform/deps.sh").read_text(encoding="utf-8")
    for dep, expected_rev in scope.get("external_deps", {}).items():
        m = re.search(rf"^fetch\s+{re.escape(dep)}\s+([0-9a-f]{{40}})\s*$", deps_sh, re.M)
        if not m:
            problems.append(f"platform/deps.sh: missing fetch pin for {dep}")
        elif m.group(1) != expected_rev:
            problems.append(f"platform/deps.sh: {dep} is {m.group(1)}, scope pins {expected_rev}")
    return problems


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    verify_packages = "--no-packages" not in argv
    imports = ROOT / "lean/Imports"
    problems = []
    problems += check_locked_tree(imports / "ethlib", imports / "ethlib.lock.json", ETHLIB_PIN)
    if (imports / "arm64.lock.json").exists():
        problems += check_locked_tree(imports / "arm64", imports / "arm64.lock.json")
    if (imports / "sail-riscv-lean.lock.json").exists():
        problems += check_locked_tree(imports / "sail-riscv-lean", imports / "sail-riscv-lean.lock.json")
    if (imports / "sail-platform.lock.json").exists():
        problems += check_locked_tree(
            ROOT / "lean/Models/SailPlatform", imports / "sail-platform.lock.json"
        )
    problems += check_manifest(ROOT, verify_packages=verify_packages)
    problems += check_external_deps(ROOT)
    if problems:
        for p in problems:
            print(p, file=sys.stderr)
        return 1
    eth_lock = json.loads((imports / "ethlib.lock.json").read_text(encoding="utf-8"))
    print(f"PASS EthLib ({len(eth_lock['sha256'])} pinned files @ {eth_lock['commit'][:12]}) and pinned imports")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
