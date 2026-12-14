#!/usr/bin/env python3
"""Stage namespace-isolated asm-crypto and asm-ssz Lean bridge sources into build/bridge/.

Resolves the EthLib (784bccaf vs 1db5572e) module-root collision by rewriting
`EthLib` -> `EthLib784` outside comments/strings inside build/bridge/, while
reusing lantern's identical Arm64, LeanRV64D, x86lean, Sail, and Mathlib.
"""

import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BRIDGE = ROOT / "build/bridge"
ETHLIB_TOKEN = re.compile(r"\bEthLib\b")


def rewrite_ethlib_outside_comments_and_strings(text: str) -> str:
    out = []
    i = 0
    n = len(text)
    depth = 0
    buf_start = 0

    def flush_code(end: int):
        nonlocal buf_start
        if buf_start < end:
            out.append(ETHLIB_TOKEN.sub("EthLib784", text[buf_start:end]))
        buf_start = end

    while i < n:
        if depth:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
                if depth == 0:
                    out.append(text[buf_start:i])
                    buf_start = i
            else:
                i += 1
        elif text.startswith("/-", i):
            flush_code(i)
            depth = 1
            i += 2
        elif text.startswith("--", i):
            flush_code(i)
            j = text.find("\n", i)
            i = n if j < 0 else j + 1
            out.append(text[buf_start:i])
            buf_start = i
        elif text[i] == "\"":
            flush_code(i)
            i += 1
            while i < n and text[i] != "\"":
                i += 2 if text[i] == "\\" else 1
            if i < n:
                i += 1
            out.append(text[buf_start:i])
            buf_start = i
        else:
            i += 1

    if depth:
        out.append(text[buf_start:n])
    else:
        flush_code(n)
    return "".join(out)


def verify_dep_pin(dep: str, expected: str):
    dep_dir = ROOT / "build/deps" / dep
    if not dep_dir.exists():
        raise SystemExit(f"prepare_bridge.py: missing dependency {dep_dir}")
    try:
        head = subprocess.check_output(["git", "-C", str(dep_dir), "rev-parse", "HEAD"], text=True).strip()
    except subprocess.CalledProcessError as exc:
        raise SystemExit(f"prepare_bridge.py: failed to read git HEAD of {dep_dir}: {exc}")
    if head != expected:
        raise SystemExit(f"prepare_bridge.py: {dep} is at {head}, expected {expected}")


def collect_sources():
    deps = ROOT / "build/deps"
    crypto = deps / "asm-crypto/lean"
    ssz = deps / "asm-ssz/lean"
    mapping = {}

    for base in (crypto / "Imports/ethlib/EthLib", ssz / "Imports/ethlib/EthLib"):
        for src in sorted(base.rglob("*.lean")):
            rel = src.relative_to(base)
            mapping[BRIDGE / "ethlib/EthLib784" / rel] = src

    for sub in ("Reference", "Models", "Proofs"):
        base = crypto / sub
        for src in sorted(base.rglob("*.lean")):
            rel = src.relative_to(crypto)
            mapping[BRIDGE / "crypto" / rel] = src

    for sub in ("Reference/SszReference", "Models/SszModels", "Proofs/SszProofs"):
        base = ssz / sub
        top = sub.split("/", 1)[1]
        for src in sorted(base.rglob("*.lean")):
            rel = src.relative_to(base)
            mapping[BRIDGE / "ssz" / top / rel] = src

    return mapping


def main():
    scope = json.loads((ROOT / "lean/verification-scope.json").read_text(encoding="utf-8"))
    ext_deps = scope.get("external_deps", {})
    for dep in ("asm-crypto", "asm-ssz"):
        if dep not in ext_deps:
            raise SystemExit(f"prepare_bridge.py: missing {dep} in lean/verification-scope.json external_deps")
        verify_dep_pin(dep, ext_deps[dep])

    mapping = collect_sources()
    written = 0
    for dst, src in mapping.items():
        text = src.read_text(encoding="utf-8")
        rewritten = rewrite_ethlib_outside_comments_and_strings(text)
        data = rewritten.encode("utf-8")
        if dst.exists() and dst.read_bytes() == data:
            continue
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(data)
        written += 1

    expected = set(mapping.keys())
    removed = 0
    if BRIDGE.exists():
        for existing in list(BRIDGE.rglob("*.lean")):
            if existing not in expected:
                existing.unlink()
                removed += 1

    stamp = {
        "asm-crypto": ext_deps["asm-crypto"],
        "asm-ssz": ext_deps["asm-ssz"],
        "files": len(mapping),
    }
    stamp_path = BRIDGE / ".stamp.json"
    stamp_bytes = (json.dumps(stamp, indent=2) + "\n").encode("utf-8")
    if not stamp_path.exists() or stamp_path.read_bytes() != stamp_bytes:
        stamp_path.parent.mkdir(parents=True, exist_ok=True)
        stamp_path.write_bytes(stamp_bytes)

    print(json.dumps({"staged_files": len(mapping), "written": written, "removed": removed}))


if __name__ == "__main__":
    main()
