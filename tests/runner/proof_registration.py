"""Read and check the `equal` registration in lean/verification-scope.json."""

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCOPE = ROOT / "lean/verification-scope.json"
ISAS = ("x86_64", "arm64", "riscv64")
NAMESPACE = {"x86_64": "X86_64", "arm64": "ARM64", "riscv64": "RISCV64"}
LABEL = {"x86_64": "x86-64", "arm64": "ARM64", "riscv64": "RISC-V"}
TARGETS = {
    "x86_64": ["linux-x86_64", "windows-x86_64", "macos-x86_64"],
    "arm64": ["linux-arm64", "windows-arm64", "macos-arm64"],
    "riscv64": ["linux-riscv64"],
}
ALLOWED_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*")
ENTRY_KEYS = {
    "theorem", "step_bound", "machine", "public_trace", "modules", "facts", "non_vacuity",
    "kind", "control_trace",
}
EXTERNAL_CALLEE_KEYS = {
    "package",
    "commit",
    "source_module",
    "theorem",
    "bridge_module",
    "bridge_theorem",
    "object_relpath",
    "object_sha256",
}


def load_scope(root=ROOT):
    return json.loads((root / "lean/verification-scope.json").read_text(encoding="utf-8"))


def load(root=ROOT):
    return load_scope(root)["equal"]


def external_callees(reg, isa):
    return reg["isas"][isa].get("external_callees", {})


def functions(reg):
    return list(reg["functions"])


def entry(reg, function, isa):
    return reg["functions"][function].get(isa)


def entries(reg, isa):
    return [(f, e) for f, e in ((f, entry(reg, f, isa)) for f in functions(reg)) if e]


def statement(reg, function, isa):
    e = entry(reg, function, isa)
    contract = reg["functions"][function]["contract"]
    if e.get("kind") == "target":
        return f"Lantern.Baseline.TargetEqual {contract}"
    return f"{contract}.spec.Equal .{isa} {e['step_bound']} ({e['machine']})"


def theorem_names(function, isa, contract):
    prefix = f"Lantern.{NAMESPACE[isa]}.{function}"
    names = [f"{prefix}.equal"]
    if (function, contract) == (
        "lantern_get_pending_balance_to_withdraw_for_builder",
        "Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI",
    ):
        names.append(f"{prefix}.ABI.equal")
    return names


def control_trace_problem(function, isa, contract, entry):
    if "control_trace" not in entry:
        return None
    theorem = entry.get("theorem")
    if entry.get("kind") == "target" or theorem not in theorem_names(function, isa, contract):
        return "control_trace requires a core equal registration"
    expected = theorem.removesuffix(".equal") + ".controlTrace"
    if entry["control_trace"] != expected:
        return f"control_trace must be {expected}"
    return None


def problems(reg, documented=None):
    found = []
    if reg.get("allowed_axioms") != ALLOWED_AXIOMS:
        found.append("global: allowed_axioms must be exactly " + ", ".join(ALLOWED_AXIOMS))
    if set(reg["isas"]) != set(ISAS):
        found.append("global: isas must be exactly " + ", ".join(ISAS))
    for isa, info in reg["isas"].items():
        if info.get("targets") != TARGETS.get(isa):
            found.append(f"{isa}: targets must be {TARGETS.get(isa)}")
        if not info.get("assumptions"):
            found.append(f"{isa}: no assumptions")
        for a in info.get("assumptions", []):
            if not a.get("assumption") or not a.get("established_by"):
                found.append(f"{isa}: every assumption needs who establishes it")
        ext_deps = load_scope(ROOT).get("external_deps", {})
        for cname, ext in info.get("external_callees", {}).items():
            where = f"external callee {cname} on {isa}"
            missing_ext = EXTERNAL_CALLEE_KEYS - set(ext)
            extra_ext = set(ext) - EXTERNAL_CALLEE_KEYS
            if missing_ext:
                found.append(f"{where}: missing keys {sorted(missing_ext)}")
            if extra_ext:
                found.append(f"{where}: unknown keys {sorted(extra_ext)}")
            pkg = ext.get("package", "")
            if pkg not in ext_deps:
                found.append(f"{where}: unknown package {pkg!r}")
            elif ext.get("commit") != ext_deps[pkg]:
                found.append(f"{where}: commit {ext.get('commit')!r} != pinned {ext_deps[pkg]!r}")
            for k in ("source_module", "theorem", "bridge_module", "bridge_theorem"):
                if k in ext and not NAME.fullmatch(ext[k]):
                    found.append(f"{where}: {k} must be one Lean name")
            bmod = ext.get("bridge_module", "")
            if bmod and not (ROOT / "lean/Proofs" / (bmod.replace(".", "/") + ".lean")).exists():
                found.append(f"{where}: bridge_module {bmod} has no source file")
            hashes = ext.get("object_sha256", {})
            if not isinstance(hashes, dict) or set(hashes) != set(TARGETS.get(isa, [])):
                found.append(f"{where}: object_sha256 must cover targets {TARGETS.get(isa, [])}")
            else:
                for tgt, hval in hashes.items():
                    if not isinstance(hval, str) or not re.fullmatch(r"[0-9a-f]{64}", hval):
                        found.append(f"{where}: invalid sha256 for {tgt}")
    for function, f in reg["functions"].items():
        if not (function.startswith("lantern_") or function in {"_start", "main", "mainCRTStartup"}):
            found.append(f"{function}: not a lantern function name")
        if not re.fullmatch(r"Lantern\.(?:Reference|Requirements)\.[A-Za-z0-9_.]+", f.get("contract", "")):
            found.append(f"{function}: contract must be Lantern.Reference.<Name> or Lantern.Requirements.<Name>")
        if documented is not None:
            if function not in documented:
                found.append(f"{function}: no document in docs/reference")
            elif any(isa in f for isa in ISAS):
                missing = {"Caller must", "Function does", "Function never"} - documented[function]
                if missing:
                    found.append(f"{function}: its document lacks " + ", ".join(sorted(missing)))
        for isa in ISAS:
            e = f.get(isa)
            if e is None:
                continue
            where = f"{function} on {isa}"
            extra = set(e) - ENTRY_KEYS
            if extra:
                found.append(f"{where}: unknown keys {sorted(extra)}")
            contract = f.get("contract", "")
            expected = theorem_names(function, isa, contract)
            if e.get("theorem") not in expected:
                found.append(f"{where}: theorem must be {' or '.join(expected)}")
            control_problem = control_trace_problem(function, isa, contract, e)
            if control_problem:
                found.append(f"{where}: {control_problem}")
            for key in ("step_bound", "public_trace", "non_vacuity"):
                if key in e and not NAME.fullmatch(e[key]):
                    found.append(f"{where}: {key} must be one Lean name")
            if e.get("kind") != "target":
                for key in ("step_bound", "machine", "public_trace", "modules"):
                    if not e.get(key):
                        found.append(f"{where}: no {key}")
            for module in e.get("modules", []):
                if not re.fullmatch(rf"LanternProofs\.{NAMESPACE[isa]}\.[A-Za-z0-9_.]+", module):
                    found.append(f"{where}: module {module} is not a LanternProofs.{NAMESPACE[isa]} module")
                elif not (ROOT / "lean/Proofs" / (module.replace(".", "/") + ".lean")).exists():
                    found.append(f"{where}: module {module} has no source file")
    return found


def documented_functions(root=ROOT):
    found = {}
    for path in sorted((root / "docs/reference").glob("*.md")):
        current = None
        for line in path.read_text(encoding="utf-8").splitlines():
            m = re.match(r"## Function `([^`]+)`", line)
            if m:
                current = found.setdefault(m.group(1), set())
            elif line.startswith("## "):
                current = None
            elif current is not None and line.startswith("### "):
                current.add(line[4:].strip())
    return found
