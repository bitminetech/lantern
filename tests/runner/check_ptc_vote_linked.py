#!/usr/bin/env python3
"""Bind both message sites and the block notification site to the same PTC vote leaf."""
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

LEAF = "lantern_ptc_vote"
# Offsets from Gloas entry symbols. The x86 offsets name the rel32 field.
# Each row contains two message calls, both notification calls and the vote
# call from the notification loop. Minimal and mainnet have different immediates.
SITES = {
    "arm64": ((356, 592, 1464, 2340, 408), (352, 588, 1416, 2276, 404)),
    "x86_64": ((407, 699, 1703, 2830, 458),) * 2,
    "riscv64": ((308, 528, 1486, 2382, 374), (308, 528, 1464, 2352, 372)),
}


def image(target, preset):
    raw, relocations = function_image(target, preset, "gloas", LEAF)
    if target != "linux-riscv64":
        ac.require(not relocations, "unexpected PTC relocations")
        return raw
    code = bytearray(raw)
    shift = 2 if preset == "minimal" else 0
    expected = [(18-shift, 136-shift, "R_RISCV_BRANCH"), (32-shift, 132-shift, "R_RISCV_BRANCH"),
                (38-shift, 132-shift, "R_RISCV_RVC_BRANCH"), (134-shift, 14, "R_RISCV_RVC_JUMP")]
    ac.require(relocations == [(i, f".local+{to:#x}", kind) for i, to, kind in expected],
               "unexpected PTC branches")
    for i, to, kind in expected:
        patch_local(code, i, kind, to)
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
            message = prefix + "lantern_gloas_on_payload_attestation_message"
            block = prefix + "lantern_gloas_on_block"
            notify = prefix + "lantern_notify_ptc_messages"
            a, b, c, d, e = SITES[isa][preset == "minimal"]
            body = image(target, preset)
            calls = []

            def follow(caller, entry, offset, callee):
                dest, disp, operand = signed_call(isa, read, entry, offset)
                site = entry + offset - int(isa == "x86_64")
                ac.require(isa != "riscv64" or (site + disp) % 2 == 0, "odd JALR address")
                calls.append(dict(caller=caller, entry=entry, site=site, target=dest, callee=callee,
                                  displacement=disp, operand=operand.hex()))
                return dest

            outer = named(block)
            inside = follow(block, outer, c, notify)
            ac.require(inside == follow(block, outer, d, notify), f"{path}: notify targets differ")
            first = named(message)
            leaf = follow(message, first, a, LEAF)
            ac.require(leaf == follow(message, first, b, LEAF) == follow(notify, inside, e, LEAF),
                       f"{path}: vote targets differ")
            ac.require(read(leaf, len(body)) == body, f"{path}: PTC vote bytes differ")
            bias = 0
            if isa == "riscv64":
                bias = 0 if leaf >= 0x80000000 else 0x80000000
                read(leaf, len(body) + 2)
                ac.require(leaf % 4 == 0 and 0x80000000 <= leaf + bias and
                           leaf + bias + len(body) + 2 <= 0x100000000, "PTC vote outside Sail RAM")
            elif isa == "arm64":
                ac.require(leaf % 4 == 0, "unaligned PTC vote code")
            else:
                ac.require(0 < leaf < 2**47 - len(body), "noncanonical PTC vote address")
            if bodies and app:
                (directory / f"ptc-vote-{preset}-{profile}.bin").write_bytes(body)
            entries.append(dict(name=LEAF, fork="gloas", profile=profile, address=leaf, bias=bias,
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
