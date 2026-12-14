#!/usr/bin/env python3
"""
Reject Lean sources that could bypass proof checks (ARCHITECTURE.md section 8).

Usage: python3 -I tests/runner/check_lean_sources.py [PATH ...]
"""

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCAN = ("lean", "tests/runner/lean")
EXEMPT_RELATIVE = {
    # Exact upstream Sail platform definitions inherited from asm-crypto;
    # verified by SHA-256 hash in check_ethlib.py and avoided by executeScalar.
    "lean/Models/SailPlatform/LeanRV64D/RiscvExtras.lean",
}
RULES = (
    ("sorry", re.compile(r"(?<![\w.'])sorry(?![\w'])")),
    ("admit", re.compile(r"(?<![\w.'])admit(?![\w'])")),
    ("native_decide", re.compile(r"(?<![\w.'])native_decide(?![\w'])")),
    ("decide +native", re.compile(r"\+\s*native(?![\w'])")),
    ("bv_decide", re.compile(r"(?<![\w.'])bv_decide(?![\w'])")),
    ("axiom declaration", re.compile(r"(?m)^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*axiom\s")),
    ("debug.skipKernelTC", re.compile(r"skipKernelTC")),
)


def strip(text):
    """Blank comments and string literals while keeping newlines."""
    out, i, n, depth = [], 0, len(text), 0
    while i < n:
        if depth:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            i += 2
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif text[i] == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i += 1
            out.append('""')
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def findings(path):
    code = strip(path.read_text(encoding="utf-8"))
    found = []
    for name, rule in RULES:
        for m in rule.finditer(code):
            found.append({"rule": name, "line": code.count("\n", 0, m.start()) + 1})
    return found


def files(paths):
    if paths:
        return [Path(p).resolve() for p in paths]
    result = []
    for base in SCAN:
        for p in sorted((ROOT / base).rglob("*.lean")):
            rel = p.relative_to(ROOT).as_posix()
            if rel in EXEMPT_RELATIVE:
                continue
            if rel.startswith("lean/Imports/arm64/") or rel.startswith("lean/Imports/sail-riscv-lean/"):
                continue
            result.append(p)
    return result


def main(paths):
    report = {"scanned": 0, "failures": {}}
    for path in files(paths):
        report["scanned"] += 1
        found = findings(path)
        if found:
            name = str(path.relative_to(ROOT)) if path.is_relative_to(ROOT) else str(path)
            report["failures"][name] = found
    report["passed"] = not report["failures"]
    print(json.dumps(report, indent=2))
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
