#!/usr/bin/env python3
"""Bind the draft eligibility decision to linked callers and both core profiles."""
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

LEAF = "lantern_produce_takes_slashing"
# Relocation offsets in node_produce_fold in fork order, followed by the
# mainnet increment. Check argument setup and both status and flag tests.
PATH = {
    "arm64": ((220,228,228,240,240,240,240,248), 8,
        ("c90640f9f52706a9e00314aae183019110f087d2c202108be3c30191", "200500b5e93b40f9e90400b4"),
        ("c90640f9f52706a9e00314aae1830191101798d2f001a0f2c202108be3c30191", "600500b5e93b40f9290500b4")),
    "x86_64": ((239,249,249,261,261,261,261,271), 0,
        ("4c89642420498b450848894424284889ef488d742420498d95803f0000488d4c2430", "4885c00f859900000048837c2430000f848d0000"),
        ("4c89642420498b450848894424284889ef488d742420498d95b8c00f00488d4c2430", "4885c00f859900000048837c2430000f848d0000")),
    "riscv64": ((182,188,188,196,196,196,196,202), 4,
        ("4ee083328a0016e44a858a859168938808f833061a011408", "59e9c26263890208"),
        ("4ee083328a0016e44a858a85b7c80f009388880b33061a011408", "49edc262638b0208")),
}
BRANCHES = [(8,212),(16,212),(28,212),(40,212),(52,212),(60,212),(72,212),(84,212),
            (96,212),(100,212),(132,196),(136,204),(144,220),(160,172),(168,192),
            (188,144),(200,96),(208,96),(216,224)]


def op(site):
    return "R_RISCV_JAL" if site in (188,200,208,216) else "R_RISCV_BRANCH"


def image(target, preset, fork, name):
    code, relocs = function_image(target, preset, fork, name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    ac.require(relocs == [(off, f".local+{to:#x}", op(off)) for off, to in BRANCHES],
               f"{name}: unexpected local branches")
    code = bytearray(code)
    for off, to in BRANCHES:
        if op(off) == "R_RISCV_BRANCH":
            patch_local(code, off, op(off), to)
            continue
        ac.require(code[off:off+4] == bytes.fromhex("6f000000"), "expected JAL x0")
        delta = (to-off) & 0x1fffff
        word = (0x6f | (delta >> 20) << 31 | ((delta >> 1) & 1023) << 21
                | ((delta >> 11) & 1) << 20 | (delta & 0xff000))
        code[off:off+4] = word.to_bytes(4, "little")
    ac.check_riscv_instruction_boundaries(code)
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
                body = image(target, preset, fork, LEAF)
                caller = f"{prefix}lantern_{fork}_node_produce_fold"
                start = named(caller)
                offsets, shift, minimal, mainnet = PATH[isa]
                setup, reload = mainnet if preset == "mainnet" else minimal
                pos = offsets[level] + (shift if preset == "mainnet" else 0)
                site = start + pos - int(isa == "x86_64")
                resume = site + slot.CALL_BYTES[isa]
                leaf, disp, operand = signed_call(isa, read, start, pos)
                ac.require(isa != "riscv64" or (site+disp) % 2 == 0, "odd JALR address")
                calls.append(dict(caller=caller, entry=start, site=site, resume=resume,
                                  displacement=disp, operand=operand.hex(), destination=leaf))
                before, after = bytes.fromhex(setup), bytes.fromhex(reload)
                ac.require(read(site-len(before), len(before)) == before, f"{path}: input pointers")
                ac.require(read(resume, len(after)) == after, f"{path}: flag load")
                ac.require(read(leaf, len(body)) == body, f"{path}: {prefix}{fork} bytes differ")
                bias = 0
                if isa == "riscv64":
                    bias = 0 if leaf >= 0x80000000 else 0x80000000
                    ac.require(leaf % 4 == 0 and 0x80000000 <= leaf + bias <= 0x100000000 - len(body),
                               f"{path}: placement outside Sail RAM")
                if isa == "arm64":
                    ac.require(leaf % 4 == 0, f"{path}: unaligned code")
                if isa == "x86_64":
                    ac.require(0 < leaf < 2**47 - len(body), f"{path}: noncanonical entry")
                if bodies and app:
                    out = directory / f"produce-takes-slashing-{preset}-{profile}.bin"
                    if level:
                        ac.require(out.read_bytes() == body, f"{path}: fork body mismatch")
                    else:
                        out.write_bytes(body)
                entries.append(dict(name=LEAF, fork=fork, profile=profile, address=leaf, bias=bias,
                                    calls=calls, body_sha256=hashlib.sha256(body).hexdigest()))
        known = syms.get(LEAF, set()) | syms.get("lx_" + LEAF, set())
        if known:
            ac.require(known == {x["address"] for x in entries}, f"{path}: unbound {LEAF}")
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
