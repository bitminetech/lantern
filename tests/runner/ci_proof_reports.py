"""Join the shared and ISA proof reports only after checking their full coverage."""

import json
import shutil
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proof_registration as reg_mod  # noqa: E402


def join(root, reports, out):
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
    reg = reg_mod.load()
    paths = []
    modules = []
    hashes = None
    for group in ("base", *reg_mod.ISAS):
        folder = reports / f"equal-reports-{group}"
        if (folder / "revision").read_text().strip() != revision:
            raise ValueError(f"{group}: wrong source revision")
        manifest = (folder / "build.sha256").read_bytes()
        if not manifest or (hashes is not None and hashes != manifest):
            raise ValueError(f"{group}: native build hashes differ or are missing")
        hashes = manifest
        path = folder / f"proofs-{group}.json"
        report = json.loads(path.read_text())
        if report.get("isa", report.get("group")) != group:
            raise ValueError(f"{group}: wrong proof report")
        for step in ("dependencies", "sources", "modules", "kernel_replay", "generated"):
            if report["steps"][step] is not True:
                raise ValueError(f"{group}: incomplete {step} check")
        modules.extend(report["proof_modules"])
        paths.append(path)
        if group == "base":
            paths.extend([folder / "revision", folder / "build.sha256"])
            continue
        required = {fn for fn, _ in reg_mod.entries(reg, group)}
        if set(report["functions"]) != required or any(
            entry["proved"] is not True for entry in report["functions"].values()
        ):
            raise ValueError(f"{group}: incomplete registered proofs")
        artifacts = folder / group / "artifacts.json"
        if set(json.loads(artifacts.read_text())["checked_targets"]) != set(reg_mod.TARGETS[group]):
            raise ValueError(f"{group}: incomplete native targets")
        paths.append(artifacts)

    # Check the union independently of the generated import lists, including
    # the library root and files that have no registered theorem of their own.
    src = root / "lean/Proofs"
    expected = sorted(".".join(p.relative_to(src).with_suffix("").parts) for p in src.rglob("*.lean"))
    if sorted(modules) != expected:
        raise ValueError("missing, duplicate or unexpected LanternProofs modules")
    for path in paths:
        dest = out.joinpath(*path.relative_to(reports).parts[1:])
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, dest)
    print(f"Checked {len(modules)} proof modules across all four groups at {revision}")


if __name__ == "__main__":
    join(reg_mod.ROOT, reg_mod.ROOT / "proof-reports", reg_mod.ROOT / "build/verification")
