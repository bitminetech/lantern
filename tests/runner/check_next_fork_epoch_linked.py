#!/usr/bin/env python3
"""Bind the next fork epoch to linked callers and both core profiles."""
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

LEAF = "lantern_next_fork_epoch"
BRANCHES = [(24, 32), (36, 72), (44, 60), (48, 60), (52, 60), (68, 36), (72, 96), (92, 36)]
# Callee-saved register frame, setup of epoch/config/local output and reload.
FRAME = {
    "x86_64": "535541544155415641574883ec38",
    "arm64": "fd7bb9a9fd030091f35301a9f55b02a9f76303a9f96b04a9fb7305a9",
    "riscv64": "597106e826ec4af04ef452f856fcdae0dee4e2e8e6eceaf0",
}
ADAPTER = {
    "x86_64": (("4889ef4c89e6488d542420", "488b44242049894608"),
               ("4889f74c89e6488d542420", "488b4424204883f8ff")),
    "arm64": (("e00314aae10315aae2830191", "e03340f9e00600f9"),
              ("e00301aae10315aae2830191", "e03340f91f0400b1")),
    "riscv64": (("4a85ce850a86", "026523b4aa00"), ("2e85ce850a86", "0265fd52")),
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
                callers = ["compute_enr_fork_id"]
                if level >= 6:
                    callers.append("compute_next_fork_digest")
                for i, suffix in enumerate(callers):
                    caller = f"{prefix}lantern_{fork}_{suffix}"
                    start = named(caller)
                    before, after = map(bytes.fromhex, ADAPTER[isa][i])
                    frame = bytes.fromhex(FRAME[isa])
                    text = read(start, 80)
                    ac.require(text.startswith(frame) and text.count(before) == 1,
                               f"{path}: unexpected frame or setup for {caller}")
                    site = start + text.index(before) + len(before)
                    resume = site + slot.CALL_BYTES[isa]
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(read(resume, len(after)) == after, f"{path}: {caller} output reload")
                    ac.require(isa != "riscv64" or (site + disp) % 2 == 0, "odd JALR address")
                    if not i:
                        leaf = dest
                    ac.require(dest == leaf, f"{path}: {caller} inconsistent leaf")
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
                    (directory / f"next-fork-epoch-{preset}-{profile}-{level}.bin").write_bytes(body)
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
