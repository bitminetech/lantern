#!/usr/bin/env python3
"""Bind the draft slashing search and its callee to linked callers and both core profiles."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_sha256_at_linked import patch_local
import check_node_store_slot_linked as slot
from check_get_seed_linked import function_image, profiles, signed_call
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader
from check_sha256_short_linked import symbol_addresses

import check_produce_in_slashing_linked as child

PARENT = "lantern_produce_slashed"
# Setup of the index word, records, byte count and result pointers, followed
# by the caller's status and output checks. Minimal first, then mainnet.
SETUP = {
    "arm64": (
        ("890640f9e93300f9e083019110f087d2c102108bc2220091e3c30191", "800300b5e93b40f9490300b5"),
        ("890640f9e93300f9e0830191101798d2f001a0f2c102108bc2220091e3c30191", "a00300b5e93b40f9690300b5")),
    "x86_64": (
        ("488b45084889442420488d7c2420498db5803f0000498d5508488d4c2430", "4885c0755e48837c2430007556"),
        ("488b45084889442420488d7c2420498db5b8c00f00498d5508488d4c2430", "4885c0755e48837c2430007556")),
    "riscv64": (
        ("8332890016e00a859168938808f8b3051a0113068a001408", "25e5c26263920206"),
        ("8332890016e00a85b7c80f009388880bb3051a0113068a001408", "2de5c26263930206")),
}
BRANCHES = [(64,156),(76,96),(88,164),(92,132),(100,132),(128,164),(152,64),(160,168)]
OFFSET = {"arm64": 192, "x86_64": 144, "riscv64": 240}


def image(target, preset, fork):
    isa = target.split("-")[1]
    raw, relocs = function_image(target, preset, fork, PARENT)
    code = bytearray(raw)
    at = child.PATH[isa][2]
    kind = {"arm64": "call", "x86_64": "rel32", "riscv64": "R_RISCV_CALL_PLT"}[isa]
    expected = [(at, child.LEAF, kind)]
    if isa == "riscv64":
        for off, to in BRANCHES:
            if off in (92,152,160):
                expected.append((off, f".local+{to:#x}", "R_RISCV_JAL"))
                ac.require(code[off:off+4] == bytes.fromhex("6f000000"), "expected JAL x0")
                d = (to-off) & 0x1fffff
                word = 0x6f | ((d >> 20) << 31) | ((d >> 1) & 1023) << 21 | ((d >> 11) & 1) << 20 | (d & 0xff000)
                code[off:off+4] = word.to_bytes(4, "little")
            else:
                expected.append((off, f".local+{to:#x}", "R_RISCV_BRANCH"))
                patch_local(code, off, "R_RISCV_BRANCH", to)
        ac.require(code[at:at+8] == bytes.fromhex("97000000e7800000"), "expected AUIPC/JALR")
        code[at+4:at+8] = (0x80e7 | (OFFSET[isa]-at) << 20).to_bytes(4, "little")
        ac.check_riscv_instruction_boundaries(code)
    elif isa == "x86_64":
        ac.require(code[at-1:at+4] == bytes.fromhex("e800000000"), "expected CALL")
        code[at:at+4] = (OFFSET[isa]-at-4).to_bytes(4, "little")
    else:
        ac.require(code[at:at+4] == bytes.fromhex("00000094"), "expected BL")
        code[at:at+4] = (0x94000000 | (OFFSET[isa]-at)//4).to_bytes(4, "little")
    ac.require(relocs == sorted(expected), f"{target}: unexpected slashing relocations {relocs}")
    return bytes(code)


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    os_name, isa = target.split("-")
    reports = []
    for path, preset, accelerated in profiles(directory, target):
        app = path.name.startswith("lantern-")
        if not app and not all_binaries:
            continue
        raw = path.read_bytes()
        mappings = tuple(executable_mappings(raw, os_name, isa))
        read = mapped_reader(raw, mappings, path)
        syms = symbol_addresses(path, nm)

        def named(name):
            choices = syms.get(name, ())
            ac.require(len(choices) == 1, f"{path}: expected one {name}")
            return next(iter(choices))

        entries = []
        for prefix in (("", "lx_") if app and isa != "riscv64" else ("",)):
            profile = "lx" if prefix or accelerated else "scalar"
            for level, fork in enumerate(ac.FORKS):
                calls = []
                body = image(target, preset, fork)
                caller = f"{prefix}lantern_{fork}_node_produce_fold"
                start = named(caller)
                offsets, shift, nested, _, _ = child.PATH[isa]
                setup, reload = SETUP[isa][preset == "mainnet"]
                pos = offsets[level] + (shift if preset == "mainnet" else 0)
                site = start + pos - int(isa == "x86_64")
                resume = site + slot.CALL_BYTES[isa]
                parent, disp, operand = signed_call(isa, read, start, pos)
                ac.require(isa != "riscv64" or (site+disp) % 2 == 0, "odd JALR address")
                calls.append(dict(caller=caller, entry=start, site=site, resume=resume,
                                  displacement=disp, operand=operand.hex(), destination=parent))
                before, after = bytes.fromhex(setup), bytes.fromhex(reload)
                ac.require(read(site-len(before), len(before)) == before, f"{path}: input pointers")
                ac.require(read(resume, len(after)) == after, f"{path}: flag load")
                ac.require(read(parent, len(body)) == body, f"{path}: {prefix}{fork} bytes differ")
                entry, delta, bits = signed_call(isa, read, parent, nested)
                inner = parent + nested - int(isa == "x86_64")
                ac.require(entry == parent + OFFSET[isa], f"{path}: misplaced membership check")
                callee = child.image(target, preset, fork, child.LEAF)
                ac.require(read(entry, len(callee)) == callee, f"{path}: membership body drift")
                calls.append(dict(caller=PARENT, entry=parent, site=inner,
                                  resume=inner+slot.CALL_BYTES[isa], displacement=delta,
                                  operand=bits.hex(), destination=entry))
                span = OFFSET[isa]+len(callee)
                bias = 0
                if isa == "riscv64":
                    bias = 0 if parent >= 0x80000000 else 0x80000000
                    ac.require(parent % 4 == 0 and 0x80000000 <= parent + bias <= 0x100000000 - span,
                               f"{path}: placement outside Sail RAM")
                if isa == "arm64":
                    ac.require(parent % 4 == 0, f"{path}: unaligned code")
                if isa == "x86_64":
                    ac.require(0 < parent < 2**47 - span, f"{path}: noncanonical entry")
                if bodies and app:
                    out = directory / f"produce-slashed-{preset}-{profile}.bin"
                    bundle = body.ljust(OFFSET[isa], bytes(1)) + callee
                    if level:
                        ac.require(out.read_bytes() == bundle, f"{path}: fork body mismatch")
                    else:
                        out.write_bytes(bundle)
                entries.append(dict(name=PARENT, fork=fork, profile=profile, address=parent, bias=bias,
                                    calls=calls, callee_sha256=hashlib.sha256(callee).hexdigest(),
                                    body_sha256=hashlib.sha256(body).hexdigest()))
        known = syms.get(PARENT, set()) | syms.get("lx_" + PARENT, set())
        if known:
            ac.require(known == {x["address"] for x in entries}, f"{path}: unbound {PARENT}")
        reports.append(dict(binary=path.name, sha256=hashlib.sha256(raw).hexdigest(), target=target,
                            preset=preset, bindings=entries))
    ac.require(reports, f"no linked products for {target}")
    return reports


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--target", required=True, choices=slot.TARGETS)
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--all-binaries", action="store_true")
    parser.add_argument("--write-bodies", action="store_true")
    args = parser.parse_args()
    for report in check_target(args.directory, args.target, args.nm, args.write_bodies, args.all_binaries):
        print(json.dumps(report, sort_keys=True))
