"""
Check that the docs and the code name the same functions (ARCHITECTURE.md
sections 5 and 11).

Usage:
  python3 -I platform/check.py build/<target> ...
    For each target built by platform/build-all.sh: reads the functions of
    the objects of its mainnet preset and of its entry point
    (build/<target>/mainnet/*.o, build/<target>/entry.o), writes them to
    build/<target>/functions.txt, and checks them.
  python3 -I platform/check.py --docs FUNCTIONS_TXT ...
    Checks the docs against the functions.txt files of all 7 targets.
Runs from the repo root; the first form inside the image from
platform/linux/Dockerfile. It exits with status 1 when any check fails.

Checks of each target:
- Names: every function starts with lantern_, but the entry point of the
  OS (_start, main or mainCRTStartup).
- Entries: every function has a "## Function" entry in docs/reference/.
Checks of the docs, with the functions of all 7 targets:
- Entries: every documented function is a function of some target.
- Roles: every entry has its "- Role:" line.

A function of a fork object, lantern_<fork>_<name>, is the function
lantern_<name> (include/forks.inc).
"""

import glob
import os
import re
import subprocess
import sys

FORKS = ("phase0", "altair", "bellatrix", "capella", "deneb", "electra", "fulu", "gloas")
ENTRY_POINTS = {"_start", "main", "mainCRTStartup"}
FORK_NAME = re.compile(r"^lantern_(?:%s)_" % "|".join(FORKS))

failures = []


def entries():
    """{function: role or None} from the documentation entries."""
    roles = {}
    for path in sorted(glob.glob("docs/reference/*.md")):
        function = None
        with open(path, encoding="utf-8") as f:
            for line in f:
                m = re.match(r"## Function `([^`]+)`", line)
                if m:
                    function = m.group(1)
                    roles[function] = None
                elif line.startswith("## "):
                    function = None
                elif function:
                    m = re.match(r"- Role: (L[012])\.", line)
                    if m:
                        roles[function] = m.group(1)
    return roles


def is_temporary(name):
    return name.startswith((".L", "ltmp", "$", "L"))


def functions(target_dir):
    """The functions defined in the mainnet objects of a target."""
    macos = os.path.basename(target_dir.rstrip("/")).startswith("macos")
    objects = sorted(glob.glob(os.path.join(target_dir, "mainnet", "*.o")))
    entry = os.path.join(target_dir, "entry.o")
    if os.path.exists(entry):
        objects.append(entry)
    if not objects:
        sys.exit(f"check.py: no objects in {target_dir}/mainnet")
    out = subprocess.run(["llvm-nm", "--defined-only", *objects],
                         check=True, capture_output=True, text=True).stdout
    names = set()
    for line in out.splitlines():
        parts = line.split()
        if len(parts) != 3 or parts[1] not in "Tt":
            continue
        name = parts[2]
        if macos and name.startswith("_"):
            name = name[1:]
        if is_temporary(name):
            continue
        names.add(FORK_NAME.sub("lantern_", name))
    return names



def _find_llvm_objdump():
    import shutil
    found = shutil.which("llvm-objdump")
    if found:
        return found
    candidate = "/home/mihir/.cache/asm-lean/llvm-23.1.5/bin/llvm-objdump"
    if os.path.exists(candidate):
        return candidate
    raise RuntimeError("llvm-objdump not found in PATH")


def _norm_symbol(name, macos=False):
    if macos and name.startswith("_"):
        name = name[1:]
    return FORK_NAME.sub("lantern_", name)


def calls(target_dir):
    """Extract sorted unique `(caller, callee)` call edges from `mainnet/*.o` and `entry.o`."""
    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    runner_dir = os.path.join(repo_root, "tests", "runner")
    if runner_dir not in sys.path:
        sys.path.insert(0, runner_dir)
    import artifact_common as ac

    base = os.path.basename(target_dir.rstrip("/"))
    os_name, isa = base.split("-", 1)
    macos = os_name == "macos"
    objects = sorted(glob.glob(os.path.join(target_dir, "mainnet", "*.o")))
    entry = os.path.join(target_dir, "entry.o")
    if os.path.exists(entry):
        objects.append(entry)

    objdump = _find_llvm_objdump()
    edges = set()

    call_reloc_kinds = {
        "R_X86_64_PLT32", "R_X86_64_PC32", "IMAGE_REL_AMD64_REL32", "X86_64_RELOC_BRANCH",
        "R_AARCH64_CALL26", "R_AARCH64_JUMP26", "IMAGE_REL_ARM64_BRANCH26", "ARM64_RELOC_BRANCH26",
        "R_RISCV_CALL_PLT", "R_RISCV_JAL", "R_RISCV_RVC_JUMP",
    }
    x86_pc_reloc_kinds = {"R_X86_64_PC32", "IMAGE_REL_AMD64_REL32"}
    sym_hdr_re = re.compile(r"^([0-9a-fA-F]+)\s+<([^>]+)>:$")
    insn_re = re.compile(r"^\s+([0-9a-fA-F]+):\s+(?:[0-9a-fA-F]{2}\s+|[0-9a-fA-F]{4,8}\s+)+\s*([A-Za-z0-9_.]+)(.*)$")
    reloc_re = re.compile(r"^\s+[0-9a-fA-F]+:\s+(\S+)\s+(\S+)\s*$")
    addr_sym_re = re.compile(r"\b0x([0-9a-fA-F]+)\s+<([^>]+)>")

    for obj_path in objects:
        with open(obj_path, "rb") as f:
            parsed = ac.parse_object(f.read(), os_name, isa)
        dis = subprocess.run([objdump, "-d", "-r", obj_path],
                             check=True, capture_output=True, text=True).stdout
        cur_fn = None
        last_mnem = None
        for line in dis.splitlines():
            m_hdr = sym_hdr_re.match(line)
            if m_hdr:
                off = int(m_hdr.group(1), 16)
                names = [n for n in parsed.func_by_offset.get(off, []) if not is_temporary(n)]
                if names:
                    cur_fn = _norm_symbol(names[0], macos=macos)
                    last_mnem = None
                elif not is_temporary(m_hdr.group(2)):
                    cur_fn = _norm_symbol(m_hdr.group(2), macos=macos)
                    last_mnem = None
                continue
            if cur_fn is None:
                continue
            m_rel = reloc_re.match(line)
            if m_rel:
                kind, raw_tgt = m_rel.group(1), m_rel.group(2)
                if kind not in call_reloc_kinds:
                    continue
                if kind in x86_pc_reloc_kinds and last_mnem not in ("call", "callq", "jmp", "jmpq"):
                    continue
                tgt = re.sub(r"[+-]0x[0-9a-fA-F]+$", "", raw_tgt)
                if tgt.startswith("*"):
                    continue
                if tgt in (".rodata", ".text", ".data", ".bss") or tgt.startswith(".rodata."):
                    continue
                if is_temporary(tgt):
                    continue
                tgt = _norm_symbol(tgt, macos=macos)
                if tgt and tgt != cur_fn:
                    edges.add((cur_fn, tgt))
                continue
            m_in = insn_re.match(line)
            if m_in:
                mnem = m_in.group(2).lower()
                rest = m_in.group(3)
                last_mnem = mnem
                if mnem in ("call", "callq", "jmp", "jmpq", "bl", "b", "jal", "j", "c.jal", "c.j"):
                    m_tgt = addr_sym_re.search(rest)
                    if m_tgt and "+" not in m_tgt.group(2):
                        tgt_addr = int(m_tgt.group(1), 16)
                        tgt_names = [n for n in parsed.func_by_offset.get(tgt_addr, []) if not is_temporary(n)]
                        if tgt_names:
                            tgt = _norm_symbol(tgt_names[0], macos=macos)
                            if tgt != cur_fn:
                                edges.add((cur_fn, tgt))
    return sorted(edges)

def check_target(target_dir, documented):
    target = os.path.basename(target_dir.rstrip("/"))
    names = functions(target_dir)
    with open(os.path.join(target_dir, "functions.txt"), "w", encoding="utf-8") as f:
        f.write("".join(n + "\n" for n in sorted(names)))
    call_edges = calls(target_dir)
    with open(os.path.join(target_dir, "calls.txt"), "w", encoding="utf-8") as f:
        f.write("".join(f"{caller} {callee}\n" for caller, callee in call_edges))
    for name in sorted(names):
        if not name.startswith("lantern_") and name not in ENTRY_POINTS:
            failures.append(f"{target}: function {name} does not start with lantern_")
        elif name not in documented:
            failures.append(f"{target}: function {name} has no documentation entry")
    print(f"check.py: {target}: {len(names)} functions")


def check_docs(lists, documented):
    if len(lists) != 7:
        failures.append(f"docs: {len(lists)} function lists, not the 7 targets")
    code = set()
    for path in lists:
        with open(path, encoding="utf-8") as f:
            code |= {line.strip() for line in f if line.strip()}
    for name, role in sorted(documented.items()):
        if name not in code:
            failures.append(f"docs: documented function {name} is in no target")
        if role is None:
            failures.append(f"docs: function {name} has no Role line")
    print(f"check.py: docs: {len(documented)} entries, {len(code)} functions in all targets")


def main():
    args = sys.argv[1:]
    if not args:
        sys.exit(__doc__)
    documented = entries()
    if args[0] == "--docs":
        check_docs(args[1:], documented)
    else:
        for target_dir in args:
            check_target(target_dir, documented)
    for line in failures:
        print(line)
    sys.exit(1 if failures else 0)


main()
