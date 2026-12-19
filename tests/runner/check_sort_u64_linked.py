#!/usr/bin/env python3
"""Bind the in-place validator sort to linked callers and both core profiles."""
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

LEAF = "lantern_sort_u64"
# Operand offsets for the two get_attesting_indices variants, both gossip
# intersections and their continuations. The Gloas vote ends in a tail jump.
PATH = {
    "x86_64": ((272,373,319,337), (0,3,0,0), (
        ("498d7d18498d7510", "31c0"),
        ("488b7c2430488d77104883c718", "488b7c2438"),
        ("488b7c2438488d77104883c718", "488b742430"))),
    "arm64": ((312,384,300,316), (16,16,8,8), (
        ("c0620091c1420091","000080d2"),
        ("e03740f90140009100600091","e03b40f9"),
        ("e03b40f90140009100600091","e93740f9"))),
    "riscv64": ((264,330,236,252), (4,4,2,2), (
        ("13058a0193050a01","0145"),
        ("2265930505016105","4265"),
        ("4265930505016105","a262"))),
}
BRANCHES = [(8,24),(20,64),(28,156),(72,152),(92,112),(100,112),
            (124,152),(148,64),(152,8)]


def op(site):
    return "R_RISCV_JAL" if site in (20,148,152) else "R_RISCV_BRANCH"


def sites(isa, preset, fork):
    offsets, increments, sequences = PATH[isa]
    names = ["get_attesting_indices", "validate_attester_slashing_gossip",
             "validate_attester_slashing_gossip"]
    for j, name in enumerate(names):
        i = j + 1 if j else int(ac.FORKS.index(fork) >= ac.FORKS.index("electra"))
        pos = offsets[i] + (increments[i] if preset == "mainnet" else 0)
        yield name, pos, sequences[j]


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
                leaf = None
                for name, pos, (setup, reload) in sites(isa, preset, fork):
                    caller = f"{prefix}lantern_{fork}_{name}"
                    start = named(caller)
                    site = start + pos - int(isa == "x86_64")
                    resume = site + slot.CALL_BYTES[isa]
                    destination, disp, operand = signed_call(isa, read, start, pos)
                    ac.require(isa != "riscv64" or (site+disp) % 2 == 0, "odd JALR address")
                    calls.append(dict(caller=caller, entry=start, site=site, resume=resume,
                                      displacement=disp, operand=operand.hex(), destination=destination))
                    before, after = bytes.fromhex(setup), bytes.fromhex(reload)
                    ac.require(read(site-len(before), len(before)) == before, f"{path}: input pointers")
                    ac.require(read(resume, len(after)) == after, f"{path}: caller continuation")
                    ac.require(leaf is None or leaf == destination, f"{path}: distinct sort bodies")
                    leaf = destination
                if fork == "gloas":
                    from check_get_indexed_payload_attestation_linked import tail
                    caller = prefix + "lantern_gloas_get_indexed_payload_attestation"
                    transfer = tail(isa, read, named(caller))
                    ac.require(transfer["target"] == leaf, f"{path}: wrong sort tail destination")
                    calls.append(dict(transfer, caller=caller, destination=leaf))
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
                    out = directory / f"sort-u64-{preset}-{profile}.bin"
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
