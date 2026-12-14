"""Keep the checked build's proof reports available to the results job.

After a clean, unfiltered check_proofs.py check base x86_64 arm64 riscv64,
run python3 -I tests/runner/proof_snapshot.py from the same checkout.
The snapshot is evidence for the recorded builds. Its digest detects stale
inputs, not forgery. Review the reports and build provenance before merging.
"""

import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

REPORTS = Path("docs/proofs")
TARGETS = {
    isa: {f"{os_name}-{isa}" for os_name in systems}
    for isa, systems in (
        ("x86_64", ("linux", "windows", "macos")),
        ("arm64", ("linux", "windows", "macos")),
        ("riscv64", ("linux",)),
    )
}
COMMON = ("dependencies", "sources", "modules", "kernel_replay", "generated")


def inputs():
    """Hash the tracked proof inputs, including requirements but excluding generated results."""
    digest = hashlib.sha256()
    names = subprocess.check_output(["git", "ls-files", "-z"]).split(b"\0")
    for name in sorted(filter(None, names)):
        path = Path(name.decode())
        if path.parts[:2] in (("docs", "proofs"), ("docs", "readme"), ("docs", "heatmap")):
            continue
        if str(path) in ("README.md", "tests/runner/tick_tables.py", "tests/runner/proof_snapshot.py"):
            continue
        data = path.read_bytes()
        if path.parent == Path("docs/reference") and path.suffix == ".md":
            data = re.sub(rb"^## Results\n.*?(?=^## |\Z)", b"", data, flags=re.M | re.S)
        digest.update(name + b"\0" + hashlib.sha256(data).digest())
    return digest.hexdigest()


def digest_file(path):
    with path.open("rb") as stream:
        h = hashlib.sha256()
        for chunk in iter(lambda: stream.read(1048576), b""):
            h.update(chunk)
        return h.hexdigest()


def passed(data, isa):
    """A missing check, skipped step or omitted OS cannot supply a proof tick."""
    expected = TARGETS[isa]
    steps = data["steps"]
    if (data["isa"] != isa or set(data["targets"]) != expected
            or any(steps.get(k) is not True for k in (*COMMON, "registration_file"))
            or "skipped" in steps.values()
            or steps.get("built_code") != dict.fromkeys(expected, True)):
        return set()
    scope = json.loads(Path("lean/verification-scope.json").read_text())["equal"]["functions"]
    good = set()
    for fn, record in data["functions"].items():
        checks = record["checks"]
        if (record["proved"] is True and record["registered"] is True
                and record["theorem"] == scope.get(fn, {}).get(isa, {}).get("theorem")
                and all(checks.get(k) is True for k in
                        ("registration", "statement", "axioms", "kernel_replay", "callees"))
                and checks["built_code"] == dict.fromkeys(expected, True)):
            good.add(fn)
    return good


def validate(reports):
    base = reports["proofs-base.json"]
    if base["group"] != "base" or any(base["steps"].get(k) is not True for k in COMMON):
        raise ValueError("base proof checks are incomplete")
    valid = set()
    for isa, targets in TARGETS.items():
        data = reports[f"proofs-{isa}.json"]
        bound = reports[f"artifacts-{isa}.json"]
        if bound["isa"] != isa or set(bound["checked_targets"]) != targets:
            raise ValueError(f"{isa} missing target bindings")
        functions = {row["function"] for row in bound["records"]
                     if re.fullmatch("[0-9a-f]{64}", row["image_sha256"]) and row["variants_checked"] > 0}
        good = passed(data, isa)
        if not good or good != functions or good != set(data["functions"]):
            raise ValueError(f"{isa} incomplete proof or image records")
        valid.update((isa, fn) for fn in good)
    return valid


def published():
    manifest = REPORTS / "manifest.json"
    if not manifest.exists():
        return set()
    try:
        index = json.loads(manifest.read_text())
        if inputs() != index["inputs_sha256"]:
            raise ValueError("verification inputs changed")
        reports = {}
        for name in ["proofs-base.json", *(f"{kind}-{isa}.json" for isa in TARGETS
                                          for kind in ("proofs", "artifacts"))]:
            path = REPORTS / name
            if digest_file(path) != index["reports_sha256"][name]:
                raise ValueError(f"{name} differs from the checked report")
            reports[name] = json.loads(path.read_text())
        return validate(reports)
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as exc:
        print(f"Ignoring proof snapshot: {exc}", file=sys.stderr)
        return set()


def save():
    root = Path("build/verification")
    paths = {f"proofs-{group}.json": root / f"proofs-{group}.json" for group in ("base", *TARGETS)}
    paths.update({f"artifacts-{isa}.json": root / isa / "artifacts.json" for isa in TARGETS})
    valid = validate({name: json.loads(path.read_text()) for name, path in paths.items()})
    targets = set().union(*TARGETS.values())
    binaries = {}
    for target in sorted(targets):
        files = sorted(p for p in (Path("build") / target).rglob("*")
                       if p.is_file() and (p.suffix in (".a", ".o", ".obj", ".lib")
                                           or p.name.startswith(("runner-", "lantern-"))))
        if not files:
            raise ValueError(f"No artifacts for {target}")
        binaries.update((str(p), digest_file(p)) for p in files)
    REPORTS.mkdir(parents=True, exist_ok=True)
    for name, path in paths.items():
        (REPORTS / name).write_bytes(path.read_bytes())
    manifest = {
        "revision": subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
        "inputs_sha256": inputs(),
        "reports_sha256": {name: digest_file(path) for name, path in paths.items()},
        "build_sha256": binaries,
    }
    (REPORTS / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(f"Published {len(valid)} checked function and ISA pairs")


if __name__ == "__main__":
    save()
