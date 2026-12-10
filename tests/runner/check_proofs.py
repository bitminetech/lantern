#!/usr/bin/env python3
"""
Check registered `equal` proofs for lantern (ARCHITECTURE.md section 8).

Enforces:
1. Registration & pinned imports (`check_ethlib.py`, `check_lean_sources.py`, `generate_proof_files.py --check`)
2. Statement (`Registered.<ISA>.<fn>.Statement`)
3. Axioms (`Registered.<ISA>.<fn>.Axioms` allowing only `propext`, `Classical.choice`, `Quot.sound`)
4. Kernel replay (`leanchecker --fresh`)
5. Callees (`build/linux-<isa>/calls.txt` when present)
6. Built-code binding (`check_<isa>_artifacts.py` when present)

Usage, from repo root with Lean v4.36.0 on PATH:
  python3 -I tests/runner/check_proofs.py check [--skip STEP,...] [--function FN,...] [GROUP ...]
"""

import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proof_registration as reg_mod  # noqa: E402
import generate_proof_files as gen  # noqa: E402

ROOT = reg_mod.ROOT
OUT = ROOT / "build/verification"
STEPS = ("statement", "axioms", "kernel_replay", "built_code", "callees", "modules")


def log(msg):
    print(f"[check_proofs {time.strftime('%H:%M:%S')}] {msg}", flush=True)


def run(args, output=None, env=None):
    log("$ " + " ".join(str(a) for a in args))
    t0 = time.time()
    res = subprocess.run(
        [str(a) for a in args],
        cwd=ROOT,
        env=env,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    if output:
        (OUT / output).parent.mkdir(parents=True, exist_ok=True)
        (OUT / output).write_text(res.stdout, encoding="utf-8")
    log(f"  exit {res.returncode} after {time.time() - t0:.1f} s")
    if res.returncode:
        print("\n".join(res.stdout.splitlines()[-40:]), flush=True)
    return res.returncode == 0, res.stdout


def python(script, *args, output=None):
    return run([sys.executable, "-I", f"tests/runner/{script}", *args], output)


def module_file(module):
    rel = module.replace(".", "/") + ".lean"
    for base in ("lean/Reference", "lean/Models", "lean/Proofs", "lean/Imports/ethlib", "tests/runner/lean"):
        path = ROOT / base / rel
        if path.exists():
            return path
    return None


def closure(modules):
    seen, todo = {}, list(modules)
    while todo:
        mod = todo.pop()
        if mod in seen:
            continue
        p = module_file(mod)
        seen[mod] = p
        if p:
            todo += re.findall(r"(?m)^\s*(?:public\s+)?import\s+([\w.']+)", p.read_text(encoding="utf-8"))
    return {p for p in seen.values() if p}


def axioms_passed(text, label, names):
    if "FORBIDDEN AXIOMS" in text:
        return False
    passed = set(re.findall(rf"AXIOMS PASS {re.escape(label)} (\S+):", text))
    return set(names) <= passed


def kernel_replay(module, output):
    lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True).strip()
    return run(["leanchecker", "--fresh", module], output, env={**os.environ, "LEAN_PATH": lean_path})


def built_code(isa, functions=None):
    script = ROOT / f"tests/runner/check_{isa}_artifacts.py"
    targets = reg_mod.TARGETS[isa]
    if not script.exists():
        return {t: False for t in targets}
    if not functions:
        ok, text = python(script.name, output=f"{isa}/artifacts.json")
        if not ok:
            return {t: False for t in targets}
        checked = set(json.loads(text).get("checked_targets", []))
        return {t: t in checked for t in targets}
    checked = set(targets)
    for fn in functions:
        ok, text = python(script.name, "--function", fn, output=f"{isa}/{fn}-artifacts.json")
        if not ok:
            return {t: False for t in targets}
        checked &= set(json.loads(text).get("checked_targets", []))
    return {t: t in checked for t in targets}


def check_isa(isa, skip, sources, deps_ok, reg, documented, only_functions=None):
    ns = reg_mod.NAMESPACE[isa]
    all_entries = dict(reg_mod.entries(reg, isa))
    if only_functions is not None:
        entries = {fn: all_entries[fn] for fn in all_entries if fn in only_functions}
    else:
        entries = all_entries
    problems = reg_mod.problems(reg, documented)
    result = {
        "isa": isa,
        "label": reg_mod.LABEL[isa],
        "targets": reg_mod.TARGETS[isa],
        "steps": {"dependencies": deps_ok, "sources": sources["passed"], "registration_file": not problems},
        "functions": {},
    }
    steps = result["steps"]
    if problems:
        steps["registration_problems"] = problems

    def skipped(step):
        if step in skip:
            steps[step] = "skipped"
            return True
        return False

    statement, axioms = {}, {}
    for fn, e in entries.items():
        if not skipped("statement"):
            statement[fn], _ = run(["lake", "build", f"Registered.{ns}.{fn}.Statement"], f"{isa}/{fn}-statement.log")
        if not skipped("axioms"):
            ok, text = run(["lake", "build", f"Registered.{ns}.{fn}.Axioms"], f"{isa}/{fn}-axioms.log")
            axioms[fn] = ok and axioms_passed(text, f"{isa} {fn}", gen.entry_theorems(e))

    kernel = False
    fn_kernel = {}
    if not skipped("kernel_replay"):
        if not entries:
            kernel = True
        elif only_functions is not None:
            for fn in entries:
                ok_st = bool(statement.get(fn)) or run(["lake", "build", f"Registered.{ns}.{fn}.Statement"], f"{isa}/{fn}-statement.log")[0]
                fn_kernel[fn] = ok_st and kernel_replay(f"Registered.{ns}.{fn}.Statement", f"{isa}/{fn}-kernel.log")[0]
            kernel = all(fn_kernel.values())
        else:
            ok_isa, _ = run(["lake", "build", f"Registered.{ns}"], f"{isa}/registered.log")
            kernel = ok_isa and kernel_replay(f"Registered.{ns}", f"{isa}/kernel.log")[0]
        steps["kernel_replay"] = kernel

    code = {t: False for t in reg_mod.TARGETS[isa]}
    if not skipped("built_code"):
        if entries:
            code = built_code(isa, list(entries) if only_functions is not None else None)
            steps["built_code"] = code
        else:
            steps["built_code"] = "not_applicable"

    if not skipped("modules"):
        if only_functions is not None and entries:
            mods = [m for e in entries.values() for m in e.get("modules", [])]
            steps["modules"], _ = run(["lake", "build", *mods], f"{isa}/modules-subset.log") if mods else (True, "")
        else:
            steps["modules"], _ = run(["lake", "build", f"Modules.{ns}"], f"{isa}/modules.log")

    failing = {ROOT / f for f in sources["failures"]}
    calls = {}
    calls_path = ROOT / f"build/linux-{isa}/calls.txt"
    if calls_path.exists():
        for line in calls_path.read_text(encoding="utf-8").splitlines():
            parts = line.split()
            if len(parts) == 2:
                calls.setdefault(parts[0], set()).add(parts[1])

    records = {}
    for fn in reg_mod.functions(reg):
        if fn not in entries:
            continue
        e = entries[fn]
        tainted = sorted(str(p.relative_to(ROOT)) for p in closure(e["modules"]) & failing)
        fn_kr = fn_kernel.get(fn, kernel) if only_functions is not None else kernel
        checks = {
            "registration": deps_ok and not problems,
            "statement": bool(statement.get(fn)),
            "axioms": bool(axioms.get(fn)) and not tainted,
            "kernel_replay": fn_kr is True,
            "built_code": dict(code),
            "callees": True if not calls.get(fn) else all(c in all_entries for c in calls[fn]),
        }
        proved = (
            all(checks[k] is True for k in ("registration", "statement", "axioms", "kernel_replay", "callees"))
            and all(checks["built_code"].get(t) for t in reg_mod.TARGETS[isa])
        )
        records[fn] = {"registered": True, "theorem": e["theorem"], "checks": checks, "proved": proved}
    result["functions"] = records
    return result


def check_base(skip, sources, deps_ok):
    result = {"group": "base", "steps": {"dependencies": deps_ok, "sources": sources["passed"]}}
    steps = result["steps"]
    if "modules" in skip:
        steps["modules"] = "skipped"
    else:
        steps["modules"], _ = run(
            ["lake", "build", "ImportedEthLib", "LanternModels", "LanternReference", "LanternProofs", "Modules.Shared"],
            "base/modules.log",
        )
    if "kernel_replay" in skip:
        steps["kernel_replay"] = "skipped"
    else:
        steps["kernel_replay"], _ = kernel_replay("LanternProofs.SmokeCheck", "base/smoke-kernel.log")
    return result


def main(argv):
    if argv[:1] != ["check"]:
        sys.exit(__doc__)
    argv, skip, only_functions = argv[1:], set(), set()
    while argv and argv[0].startswith("--"):
        if argv[0] == "--skip":
            skip |= set(argv[1].split(","))
            argv = argv[2:]
        elif argv[0] == "--function":
            only_functions |= {f for f in argv[1].split(",") if f}
            argv = argv[2:]
        else:
            sys.exit(f"unknown option: {argv[0]}")
    reg = reg_mod.load()
    if only_functions:
        missing = [fn for fn in sorted(only_functions) if fn not in reg["functions"]]
        if missing:
            sys.exit(f"function(s) not registered in lean/verification-scope.json: {', '.join(missing)}")
    if argv:
        groups = argv
    elif only_functions:
        groups = [
            isa for isa in reg_mod.ISAS
            if any(reg_mod.entry(reg, fn, isa) for fn in only_functions)
        ]
        if not groups:
            sys.exit(f"no ISA entries registered for function(s): {', '.join(sorted(only_functions))}")
    else:
        groups = ["base", *reg_mod.ISAS]
    if not set(groups) <= set(reg_mod.ISAS) | {"base"} or not skip <= set(STEPS):
        sys.exit(__doc__)
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if not version.startswith("Lean (version 4.36.0,"):
        sys.exit(f"expected pinned Lean 4.36.0, found: {version}")
    OUT.mkdir(parents=True, exist_ok=True)
    deps_ok, _ = python("check_ethlib.py", output="dependencies.json")
    _, src_text = python("check_lean_sources.py", output="sources.json")
    sources = json.loads(src_text)
    gen_ok, _ = python("generate_proof_files.py", "--check", output="generated.log")
    documented = reg_mod.documented_functions()
    failed = not (deps_ok and sources["passed"] and gen_ok)
    fn_filter = only_functions or None
    for group in groups:
        if group == "base":
            res = check_base(skip, sources, deps_ok)
        else:
            res = check_isa(group, skip, sources, deps_ok, reg, documented, only_functions=fn_filter)
        res["steps"]["generated"] = gen_ok
        if fn_filter and group != "base":
            suffix = next(iter(fn_filter)) if len(fn_filter) == 1 else "subset"
            out_name = f"proofs-{group}-{suffix}.json"
        else:
            out_name = f"proofs-{group}.json"
        (OUT / out_name).write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
        flat = [
            v
            for k, val in res["steps"].items()
            if k not in ("registration_problems",)
            for v in (val.values() if isinstance(val, dict) else [val])
        ]
        failed |= any(v is False for v in flat)
        failed |= any(not fn_res.get("proved") for fn_res in res.get("functions", {}).values())
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
