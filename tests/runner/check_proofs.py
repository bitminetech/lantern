#!/usr/bin/env python3
"""
Check registered `equal` proofs for lantern (ARCHITECTURE.md section 8).

Enforces:
1. Registration & pinned imports (`check_ethlib.py`, `check_lean_sources.py`, `generate_proof_files.py --check`)
2. Statement (`Registered.<ISA>.<fn>.Statement`)
3. Axioms (`Registered.<ISA>.<fn>.Axioms` allowing only `propext`, `Classical.choice`, `Quot.sound`)
4. Kernel replay (`leanchecker --fresh`)
5. Callees (internal and external call relocations and any supplied build call graph)
6. Built-code binding (`check_<isa>_artifacts.py` when present)

Usage, from repo root with Lean v4.36.0 on PATH:
  python3 -I tests/runner/check_proofs.py check [--skip STEP,...] [--function FN,...] [GROUP ...]
"""

from concurrent.futures import ThreadPoolExecutor
import json
import os
import re
import subprocess
import sys
import threading
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac  # noqa: E402
import check_lean_sources as cls_mod  # noqa: E402
import generate_proof_files as gen  # noqa: E402
import prepare_bridge  # noqa: E402
import proof_registration as reg_mod  # noqa: E402

ROOT = reg_mod.ROOT
OUT = ROOT / "build/verification"
STEPS = ("statement", "axioms", "kernel_replay", "built_code", "callees", "modules")
LOG_LOCK = threading.Lock()


def log(msg):
    with LOG_LOCK:
        print(f"[check_proofs {time.strftime('%H:%M:%S')}] {msg}", flush=True)


def run(args, output=None, env=None):
    cmd_str = " ".join(str(a) for a in args)
    log("$ " + cmd_str)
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
    dt = time.time() - t0
    with LOG_LOCK:
        print(f"[check_proofs {time.strftime('%H:%M:%S')}]   exit {res.returncode} after {dt:.1f} s ({cmd_str})", flush=True)
        if res.returncode:
            print("\n".join(res.stdout.splitlines()[-40:]), flush=True)
    return res.returncode == 0, res.stdout


def python(script, *args, output=None):
    return run([sys.executable, "-I", f"tests/runner/{script}", *args], output)


def module_file(module):
    rel = module.replace(".", "/") + ".lean"
    for base in (
        "lean/Reference",
        "lean/Models",
        "lean/Proofs",
        "lean/Imports/ethlib",
        "tests/runner/lean",
        "build/bridge/crypto",
        "build/bridge/ethlib",
        "build/bridge/ssz",
    ):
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


def get_lean_path():
    return subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True).strip()


def kernel_replay(module, output, lean_path=None):
    if lean_path is None:
        lean_path = get_lean_path()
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


def load_calls(isa):
    calls = {}
    calls_path = ROOT / f"build/linux-{isa}/calls.txt"
    if calls_path.exists():
        for line in calls_path.read_text(encoding="utf-8").splitlines():
            parts = line.split()
            if len(parts) == 2:
                calls.setdefault(parts[0], set()).add(parts[1])
    return calls


def needed_external_callees(ext_callees, calls, entries, only_functions):
    if not ext_callees:
        return set()
    if only_functions is None:
        return set(ext_callees)
    needed = set()
    for fn in entries:
        needed |= calls.get(fn, set()) & set(ext_callees)
    return needed


def _select_entries(reg, isa, only_functions=None):
    all_entries = dict(reg_mod.entries(reg, isa))
    if only_functions is not None:
        entries = {fn: all_entries[fn] for fn in all_entries if fn in only_functions}
    else:
        entries = all_entries
    return all_entries, entries


def _batch_lake_builds(isa_groups, reg, skip, only_functions):
    """Run batched `lake build` phases sequentially to avoid Lake lock contention."""
    per_isa = {}
    for isa in isa_groups:
        ns = reg_mod.NAMESPACE[isa]
        all_entries, entries = _select_entries(reg, isa, only_functions)
        ext_callees = reg_mod.external_callees(reg, isa)
        calls = load_calls(isa)
        # Include internal tail transfers as well as calls to external proofs,
        # even when a scoped build supplied no supplemental call graph.
        for fn in entries:
            image = ac.lean_image_path(ROOT, isa, fn)
            if image.is_file():
                _, _, images, relocations, _ = ac.parse_lean_image(image, isa)
                for idx, row in relocations.items():
                    for off, target, kind in row:
                        if kind not in ac.CALL_RELOC_KINDS[isa]:
                            continue
                        if isa == "x86_64" and (off < 1 or images[idx][off-1] not in (0xE8, 0xE9)):
                            continue
                        if target in ext_callees or target.startswith(("lantern_", "lx_lantern_")):
                            calls.setdefault(fn, set()).add(target)
        needed_ext = needed_external_callees(ext_callees, calls, entries, only_functions)
        per_isa[isa] = {
            "ns": ns,
            "all_entries": all_entries,
            "entries": entries,
            "ext_callees": ext_callees,
            "calls": calls,
            "needed_ext": needed_ext,
            "ext_axioms_ok": {},
            "statement": {},
            "axioms": {},
            "reg_built": False,
            "modules_ok": None,
        }

    if "statement" not in skip:
        stmt_targets = [
            (isa, fn, f"Registered.{per_isa[isa]['ns']}.{fn}.Statement")
            for isa in isa_groups
            for fn in per_isa[isa]["entries"]
        ]
        if stmt_targets:
            ok, out_txt = run(["lake", "build", *(t for _, _, t in stmt_targets)], "batch-statements.log")
            if ok:
                for isa, fn, _ in stmt_targets:
                    per_isa[isa]["statement"][fn] = True
                    (OUT / f"{isa}/{fn}-statement.log").parent.mkdir(parents=True, exist_ok=True)
                    (OUT / f"{isa}/{fn}-statement.log").write_text(out_txt, encoding="utf-8")
            else:
                for isa, fn, tgt in stmt_targets:
                    st_ok, _ = run(["lake", "build", tgt], f"{isa}/{fn}-statement.log")
                    per_isa[isa]["statement"][fn] = st_ok

    if "axioms" not in skip:
        ax_targets = [
            (isa, fn, e, f"Registered.{per_isa[isa]['ns']}.{fn}.Axioms")
            for isa in isa_groups
            for fn, e in per_isa[isa]["entries"].items()
        ]
        if ax_targets:
            ok, out_txt = run(["lake", "build", *(t for _, _, _, t in ax_targets)], "batch-axioms.log")
            for isa, fn, e, tgt in ax_targets:
                if ok and axioms_passed(out_txt, f"{isa} {fn}", gen.entry_theorems(e)):
                    per_isa[isa]["axioms"][fn] = True
                    (OUT / f"{isa}/{fn}-axioms.log").parent.mkdir(parents=True, exist_ok=True)
                    (OUT / f"{isa}/{fn}-axioms.log").write_text(out_txt, encoding="utf-8")
                else:
                    ax_ok, ax_txt = run(["lake", "build", tgt], f"{isa}/{fn}-axioms.log")
                    per_isa[isa]["axioms"][fn] = ax_ok and axioms_passed(
                        ax_txt, f"{isa} {fn}", gen.entry_theorems(e)
                    )
        ext_targets = [
            (isa, f"Registered.{per_isa[isa]['ns']}.ExternalCallees")
            for isa in isa_groups
            if per_isa[isa]["needed_ext"]
        ]
        if ext_targets:
            ok, out_txt = run(["lake", "build", *(t for _, t in ext_targets)], "batch-ext-axioms.log")
            for isa, tgt in ext_targets:
                ext = per_isa[isa]["ext_callees"]
                if ok:
                    ext_txt = out_txt
                    ext_built = True
                    (OUT / f"{isa}/external-axioms.log").parent.mkdir(parents=True, exist_ok=True)
                    (OUT / f"{isa}/external-axioms.log").write_text(out_txt, encoding="utf-8")
                else:
                    ext_built, ext_txt = run(["lake", "build", tgt], f"{isa}/external-axioms.log")
                for cname, meta in ext.items():
                    per_isa[isa]["ext_axioms_ok"][cname] = ext_built and axioms_passed(
                        ext_txt, f"{isa} external", [meta["theorem"], meta["bridge_theorem"]]
                    )

    if "kernel_replay" not in skip and only_functions is None:
        reg_targets = [
            (isa, f"Registered.{per_isa[isa]['ns']}")
            for isa in isa_groups
            if per_isa[isa]["entries"]
        ]
        if reg_targets:
            ok, out_txt = run(["lake", "build", *(t for _, t in reg_targets)], "batch-registered.log")
            if ok:
                for isa, _ in reg_targets:
                    per_isa[isa]["reg_built"] = True
                    (OUT / f"{isa}/registered.log").parent.mkdir(parents=True, exist_ok=True)
                    (OUT / f"{isa}/registered.log").write_text(out_txt, encoding="utf-8")
            else:
                for isa, tgt in reg_targets:
                    reg_ok, _ = run(["lake", "build", tgt], f"{isa}/registered.log")
                    per_isa[isa]["reg_built"] = reg_ok

    if "modules" not in skip:
        if only_functions is not None:
            mods_by_isa = {
                isa: [m for e in per_isa[isa]["entries"].values() for m in e.get("modules", [])]
                for isa in isa_groups
            }
            all_mods = list(dict.fromkeys(m for mods in mods_by_isa.values() for m in mods))
            if all_mods:
                ok, out_txt = run(["lake", "build", *all_mods], "batch-modules-subset.log")
                if ok:
                    for isa, mods in mods_by_isa.items():
                        per_isa[isa]["modules_ok"] = True
                        if mods:
                            (OUT / f"{isa}/modules-subset.log").parent.mkdir(parents=True, exist_ok=True)
                            (OUT / f"{isa}/modules-subset.log").write_text(out_txt, encoding="utf-8")
                else:
                    for isa, mods in mods_by_isa.items():
                        if mods:
                            per_isa[isa]["modules_ok"], _ = run(["lake", "build", *mods], f"{isa}/modules-subset.log")
                        else:
                            per_isa[isa]["modules_ok"] = True
            else:
                for isa in isa_groups:
                    per_isa[isa]["modules_ok"] = True
        else:
            mod_targets = [(isa, f"Modules.{per_isa[isa]['ns']}") for isa in isa_groups]
            if mod_targets:
                ok, out_txt = run(["lake", "build", *(t for _, t in mod_targets)], "batch-modules.log")
                if ok:
                    for isa, _ in mod_targets:
                        per_isa[isa]["modules_ok"] = True
                        (OUT / f"{isa}/modules.log").parent.mkdir(parents=True, exist_ok=True)
                        (OUT / f"{isa}/modules.log").write_text(out_txt, encoding="utf-8")
                else:
                    for isa, tgt in mod_targets:
                        per_isa[isa]["modules_ok"], _ = run(["lake", "build", tgt], f"{isa}/modules.log")

    return per_isa


def check_isa(isa, skip, sources, deps_ok, reg, documented, only_functions=None, prebuilt=None, lean_path=None):
    if prebuilt is None:
        prebuilt = _batch_lake_builds([isa], reg, skip, only_functions)[isa]
    ns = prebuilt["ns"]
    all_entries = prebuilt["all_entries"]
    entries = prebuilt["entries"]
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

    statement = dict(prebuilt["statement"])
    axioms = dict(prebuilt["axioms"])
    skipped("statement")
    skipped("axioms")

    kernel = False
    fn_kernel = {}
    if not skipped("kernel_replay"):
        if not entries:
            kernel = True
        elif only_functions is not None:
            for fn in entries:
                ok_st = bool(statement.get(fn)) or prebuilt["statement"].get(fn, False)
                if not ok_st and "statement" in skip:
                    ok_st = (OUT / f"{isa}/{fn}-statement.log").exists()
                fn_kernel[fn] = ok_st and kernel_replay(
                    f"Registered.{ns}.{fn}.Statement", f"{isa}/{fn}-kernel.log", lean_path=lean_path
                )[0]
            kernel = all(fn_kernel.values())
        else:
            ok_isa = prebuilt["reg_built"]
            kernel = ok_isa and kernel_replay(f"Registered.{ns}", f"{isa}/kernel.log", lean_path=lean_path)[0]
        steps["kernel_replay"] = kernel

    code = {t: False for t in reg_mod.TARGETS[isa]}
    if not skipped("built_code"):
        if entries:
            code = built_code(isa, list(entries) if only_functions is not None else None)
            steps["built_code"] = code
        else:
            steps["built_code"] = "not_applicable"

    if not skipped("modules"):
        steps["modules"] = bool(prebuilt["modules_ok"])

    failing = {ROOT / f for f in sources["failures"]}
    ext_callees = prebuilt["ext_callees"]
    calls = prebuilt["calls"]
    needed_ext = prebuilt["needed_ext"]
    ext_verified = {}
    if ext_callees:
        ext_obj_ok = False
        if "built_code" in skip:
            ext_obj_ok = True
        else:
            try:
                ac.verify_external_callees(isa, root=ROOT)
                ext_obj_ok = True
            except Exception:
                ext_obj_ok = False
        ext_kr_ok = True
        if needed_ext and "kernel_replay" not in skip:
            ext_kr_ok = kernel_replay(
                f"Registered.{ns}.ExternalCallees", f"{isa}/external-kernel.log", lean_path=lean_path
            )[0]
        for cname, meta in ext_callees.items():
            ext_closure = closure([meta["source_module"], meta["bridge_module"]])
            ext_src_ok = all(not cls_mod.findings(p) for p in ext_closure)
            if cname in needed_ext:
                ext_ax_ok = True if "axioms" in skip else bool(prebuilt["ext_axioms_ok"].get(cname))
                ext_verified[cname] = deps_ok and not problems and ext_src_ok and ext_ax_ok and ext_kr_ok and ext_obj_ok
            else:
                ext_verified[cname] = "skipped" if (deps_ok and not problems and ext_src_ok and ext_obj_ok) else False
        steps["external_callees"] = ext_verified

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
            "callees": True if not calls.get(fn) else all((c in all_entries) or (ext_verified.get(c) is True) for c in calls[fn]),
        }
        proved = (
            all(checks[k] is True for k in ("registration", "statement", "axioms", "kernel_replay", "callees"))
            and all(checks["built_code"].get(t) for t in reg_mod.TARGETS[isa])
        )
        records[fn] = {"registered": True, "theorem": e["theorem"], "checks": checks, "proved": proved}
    result["functions"] = records
    return result


def check_base(skip, sources, deps_ok, prebuilt_modules_ok=None, lean_path=None):
    result = {"group": "base", "steps": {"dependencies": deps_ok, "sources": sources["passed"]}}
    steps = result["steps"]
    if "modules" in skip:
        steps["modules"] = "skipped"
    elif prebuilt_modules_ok is not None:
        steps["modules"] = prebuilt_modules_ok
    else:
        steps["modules"], _ = run(
            ["lake", "build", "ImportedEthLib", "LanternModels", "LanternReference", "LanternProofs", "Modules.Shared"],
            "base/modules.log",
        )
    if "kernel_replay" in skip:
        steps["kernel_replay"] = "skipped"
    else:
        steps["kernel_replay"], _ = kernel_replay("LanternProofs.SmokeCheck", "base/smoke-kernel.log", lean_path=lean_path)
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
    prepare_bridge.main()
    deps_ok, _ = python("check_ethlib.py", output="dependencies.json")
    _, src_text = python("check_lean_sources.py", output="sources.json")
    sources = json.loads(src_text)
    gen_ok, _ = python("generate_proof_files.py", "--check", output="generated.log")
    documented = reg_mod.documented_functions()
    failed = not (deps_ok and sources["passed"] and gen_ok)
    fn_filter = only_functions or None

    base_modules_ok = None
    if "base" in groups and "modules" not in skip:
        base_modules_ok, _ = run(
            ["lake", "build", "ImportedEthLib", "LanternModels", "LanternReference", "LanternProofs", "Modules.Shared"],
            "base/modules.log",
        )

    isa_groups = [g for g in groups if g != "base"]
    prebuilt_by_isa = _batch_lake_builds(isa_groups, reg, skip, fn_filter) if isa_groups else {}

    lean_path = None
    if "kernel_replay" not in skip:
        # Ensure SmokeCheck / Statement targets needed when --skip statement was passed are built before parallel replay.
        if "statement" in skip and fn_filter is not None:
            stmt_targets = [
                f"Registered.{prebuilt_by_isa[isa]['ns']}.{fn}.Statement"
                for isa in isa_groups
                for fn in prebuilt_by_isa[isa]["entries"]
            ]
            if stmt_targets:
                ok_st, _ = run(["lake", "build", *stmt_targets], "batch-statements-for-replay.log")
                if ok_st:
                    for isa in isa_groups:
                        for fn in prebuilt_by_isa[isa]["entries"]:
                            prebuilt_by_isa[isa]["statement"][fn] = True
                else:
                    for isa in isa_groups:
                        ns = prebuilt_by_isa[isa]["ns"]
                        for fn in prebuilt_by_isa[isa]["entries"]:
                            prebuilt_by_isa[isa]["statement"][fn], _ = run(
                                ["lake", "build", f"Registered.{ns}.{fn}.Statement"], f"{isa}/{fn}-statement.log"
                            )
        lean_path = get_lean_path()

    results = {}
    if "base" in groups:
        results["base"] = check_base(
            skip, sources, deps_ok, prebuilt_modules_ok=base_modules_ok, lean_path=lean_path
        )

    if isa_groups:
        workers = min(3, len(isa_groups))
        with ThreadPoolExecutor(max_workers=workers) as pool:
            futures = {
                isa: pool.submit(
                    check_isa,
                    isa,
                    skip,
                    sources,
                    deps_ok,
                    reg,
                    documented,
                    only_functions=fn_filter,
                    prebuilt=prebuilt_by_isa[isa],
                    lean_path=lean_path,
                )
                for isa in isa_groups
            }
            for isa in isa_groups:
                results[isa] = futures[isa].result()

    for group in groups:
        res = results[group]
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
