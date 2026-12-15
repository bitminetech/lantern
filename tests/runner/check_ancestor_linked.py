#!/usr/bin/env python3
"""Bind the ancestor to linked callers and both core profiles."""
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

LEAF = "lantern_ancestor"
BRANCHES = [(40, 64), (52, 28)]
# Each wrapper is split at its signed direct call. Before Gloas the public
# ABI supplies only the index, so the wrapper creates a two-word node.
WRAPPER = {
    "x86_64": (("4883ec3848894c2428488b36488b124889342448c7442408020000004889542410488d3424488d542410488d4c2418",
                "4885c0750a488b5424184c8b4c24204885c07508488b4c24284889114883c438c3"),
               ("4883ec08", "4883c408c3")),
    "arm64": (("fd7bbca9fd030091e31f00f9210040f9420040f9e10b00f9470080d2e70f00f9e21300f9e1430091e2830091e3a30091",
               "600000b5e11740f9e71b40f9600000b5e31f40f9610000f9fd7bc4a8c0035fd6"),
              ("fd7bbfa9fd030091", "fd7bc1a8c0035fd6")),
    "riscv64": (("397106f836f48c6110622ee089431ee432e88a8510083408", "19e1e265827319e1a2768ce2c27021618280"),
                ("411106e0", "826041018280")),
}


def image(target, preset, fork, name):
    code, relocs = function_image(target, preset, fork, name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    ac.require(relocs == [(off, f".local+{to:#x}", "R_RISCV_BRANCH") for off, to in BRANCHES],
               f"{name}: unexpected local branches")
    code = bytearray(code)
    for off, to in BRANCHES:
        patch_local(code, off, "R_RISCV_BRANCH", to)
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
                caller = f"{prefix}lantern_{fork}_get_ancestor"
                start = named(caller)
                before, after = map(bytes.fromhex, WRAPPER[isa][level == 7])
                ac.require(read(start, len(before)) == before, f"{path}: {caller} argument setup")
                site = start + len(before)
                resume = site + slot.CALL_BYTES[isa]
                leaf, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                ac.require(read(resume, len(after)) == after, f"{path}: {caller} output reload")
                ac.require(isa != "riscv64" or (site + disp) % 2 == 0, "odd JALR address")
                calls.append(dict(caller=caller, entry=start, site=site, resume=resume,
                                  displacement=disp, operand=operand.hex()))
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
                    (directory / f"ancestor-{preset}-{profile}-{level}.bin").write_bytes(body)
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
