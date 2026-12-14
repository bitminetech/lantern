"""
Write the tick table of every documented function into the Results section of its
document (ARCHITECTURE.md section 10).

Usage: python3 -I tests/runner/tick_tables.py RESULTS_DIR
Use --proofs-only instead of RESULTS_DIR to refresh only the equal column.
Runs from the repo root.

- RESULTS_DIR holds results-<os>-<isa>-<fork>.txt: the output of tests/runner/run.sh
  (or run.ps1) of each target and fork. Its "FUNCTION <symbol> PASS" and
  "FUNCTION <symbol> FAIL" lines name each function the runners called, and
  whether every process that called it passed.
- A symbol lantern_<fork>_<name> of a fork object counts for lantern_<name>.
- If build/verification/proofs-<isa>.json exists, a function whose `equal` checks all
  passed on all 3 ISAs (or on that ISA across every supported OS) gets ✅ in `equal`.
  When no fresh reports are present, use the snapshot in docs/proofs only
  if its inputs and reports match. Otherwise the equal cells stay empty.
"""

import glob
import json
import os
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proof_snapshot

OSES = ("linux", "windows", "macos")
ISAS = (("x86_64", "x86-64"), ("arm64", "ARM64"), ("riscv64", "RISC-V"))
FORKS = ("phase0", "altair", "bellatrix", "capella", "deneb", "electra", "fulu", "gloas")
SUPPORTED = {(o, i) for o in OSES for i, _ in ISAS} - {("windows", "riscv64"), ("macos", "riscv64")}
TICK = "✅"
MARKER = "<!-- CI generates the tick table for each function here. -->"
FORK_SYMBOL = re.compile(r"^lantern_(?:%s)_" % "|".join(FORKS))


def documented():
    """[(path, [function])] in document order."""
    docs = []
    for path in sorted(glob.glob("docs/reference/*.md")):
        with open(path, encoding="utf-8") as f:
            functions = re.findall(r"^## Function `([^`]+)`", f.read(), re.M)
        if functions:
            docs.append((path, functions))
    return docs


def results(results_dir, os_name, isa):
    """{function: passed} of a target, or None when a fork's results are missing."""
    out = {}
    for fork in FORKS:
        path = os.path.join(results_dir, f"results-{os_name}-{isa}-{fork}.txt")
        if not os.path.exists(path):
            return None
        with open(path, encoding="utf-8", errors="replace") as f:
            for m in re.finditer(r"^FUNCTION (\S+) (PASS|FAIL)\s*$", f.read(), re.M):
                name = FORK_SYMBOL.sub("lantern_", m.group(1))
                out[name] = out.get(name, True) and m.group(2) == "PASS"
    return out


def proof_results():
    """Read a complete build or its published snapshot, without mixing runs."""
    folder = Path("build/verification")
    if not any((folder / f"proofs-{isa}.json").exists() for isa, _ in ISAS):
        return dict.fromkeys(proof_snapshot.published(), True)
    proved = {}
    for isa, _ in ISAS:
        path = folder / f"proofs-{isa}.json"
        if path.exists():
            for fn in proof_snapshot.passed(json.loads(path.read_text()), isa):
                proved[isa, fn] = True
    return proved


def existing_targets():
    """Keep the last vector results intact during a proof-only publication."""
    targets = {target: {} for target in SUPPORTED}
    for path, functions in documented():
        text = Path(path).read_text().split(MARKER, 1)[1]
        for fn in functions:
            heading = f"### `{fn}`\n"
            if text.count(heading) != 1:
                raise ValueError(f"{path}: expected one results table for {fn}")
            rows = text.split(heading, 1)[1].splitlines()[3:6]
            for index, (isa, label) in enumerate(ISAS):
                cells = [cell.strip() for cell in rows[index].split("|")[1:-1]]
                if len(cells) != 5 or cells[0] != label or any(c not in ("", TICK) for c in cells[1:]):
                    raise ValueError(f"{path}: invalid {label} results for {fn}")
                for os_name, value in zip(OSES, cells[1:4]):
                    if (os_name, isa) in SUPPORTED:
                        targets[os_name, isa][fn] = value == TICK
    return targets


def table(function, targets, proved):
    lines = [f"### `{function}`", "", "| ISA | Linux | Windows | macOS | `equal` |", "|---|---|---|---|---|"]
    for isa, label in ISAS:
        cells = []
        for o in OSES:
            r = targets.get((o, isa))
            cells.append(TICK if r is not None and r.get(function) is True else "")
        eq = TICK if proved.get((isa, function)) is True else ""
        lines.append("| " + " | ".join([label] + cells + [eq]) + " |")
    return "\n".join(lines)


def main(results_dir):
    if results_dir == "--proofs-only":
        targets = existing_targets()
    else:
        targets = {(o, i): results(results_dir, o, i) for o, i in sorted(SUPPORTED)}
    proved = proof_results()
    for path, functions in documented():
        with open(path, encoding="utf-8") as f:
            text = f.read()
        m = re.search(r"^## Results\n", text, re.M)
        if not m:
            sys.exit(f"{path}: no Results section")
        end = re.search(r"^## ", text[m.end():], re.M)
        rest = text[m.end() + end.start():] if end else ""
        tables = "\n\n".join(table(f, targets, proved) for f in functions)
        new = text[: m.end()] + "\n" + MARKER + "\n\n" + tables + "\n" + ("\n" + rest if rest else "")
        if new != text:
            with open(path, "w", encoding="utf-8") as f:
                f.write(new)
            print(f"updated {path}")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: tick_tables.py RESULTS_DIR")
    main(sys.argv[1])
