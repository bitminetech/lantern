#!/usr/bin/env python3
"""Check each pending deposit body and direct call at its linked address."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
import check_node_store_slot_linked as slot
from check_get_seed_linked import function_image, profiles, signed_call
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses

from check_node_pending_linked import link_local_branches
from functools import cache
import struct

APPEND = "lantern_append_pending_deposit"
FORKS = ("electra", "fulu", "gloas")
FIXED = {"mainnet": (0x29c2e8, 0x29c4e8, 0x2fd740), "minimal": (0x28e8, 0x2968, 0x3948)}


@cache
def geometry(directory, preset, prefix, fork, os_name, isa):
    obj = archive_object(directory, preset, prefix, fork, os_name, isa)
    anchor = f"{prefix}lantern_{fork}_process_deposit_request"
    leaf = obj.functions[APPEND]
    return obj, leaf.offset - obj.text_labels[anchor]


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
        for prefix in (("", "lx_") if app and isa != "riscv64" else (("lx_" if accelerated else ""),)):
            profile = "lx" if prefix else "scalar"
            blob = bytearray()
            for index, fork in enumerate(FORKS):
                stem = (prefix if app else "") + "lantern_" + fork + "_"
                obj, offset = geometry(directory, preset, prefix, fork, os_name, isa)
                leaf = named(stem + "process_deposit_request") + offset
                expected, relocs = function_image(target, preset, fork, APPEND)
                ac.require(isa == "riscv64" or not relocs, f"{path}: unexpected relocation")
                body = link_local_branches(expected, relocs)
                if isa == "riscv64":
                    ac.check_riscv_instruction_boundaries(body)
                if isa == "riscv64":
                    # R_RISCV_ALIGN changes distances between functions at link time.
                    anchor = named(stem + "queue_excess_active_balance")
                    span = obj.functions["lantern_queue_excess_active_balance"].size
                    text = read(anchor, span)
                    hits = [addr for addr in syms[APPEND] if slot.decoded_calls(isa, text, anchor, addr)]
                    ac.require(len(hits) == 1, f"{path}: ambiguous RISC-V append target {hits}")
                    leaf = hits[0]
                code = read(leaf, len(body) + (2 if isa == "riscv64" else 0))
                ac.require(code[:len(body)] == body, f"{path}: {stem}append_pending_deposit bytes")
                ac.require(isa == "x86_64" or leaf % 4 == 0, f"{path}: code alignment")
                ac.require(isa != "x86_64" or 0 < leaf < 2**47 - len(code), f"{path}: noncanonical PC")
                bias = 0x80000000 if isa == "riscv64" and leaf < 0x80000000 else 0
                if isa == "riscv64":
                    ac.require(0x80000000 <= leaf+bias <= 0x100000000-len(code), f"{path}: Sail RAM")
                calls = []
                callers = ["process_deposit_request", "queue_excess_active_balance"]
                if fork == "electra":
                    callers += ["apply_deposit", "upgrade_to_electra"]
                for name in callers:
                    fn = obj.functions["lantern_" + name]
                    start = named(stem + name)
                    ac.require(isa == "riscv64" or start - leaf == fn.offset - obj.functions[APPEND].offset,
                               f"{path}: caller placement {stem}{name}")
                    caller = read(start, fn.size)
                    sites = slot.decoded_calls(isa, caller, start, leaf)
                    if name == "process_deposit_request":
                        ac.require(not sites, f"{path}: unexpected append call in {stem}{name}")
                        continue
                    ac.require(len(sites) == 1, f"{path}: {stem}{name} calls at {sites}")
                    site = start + sites[0]
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == leaf and (isa != "riscv64" or (site+disp) % 2 == 0),
                               f"{path}: wrong append target")
                    calls.append(dict(caller=stem + name, entry=start, site=site, target=dest,
                                      resume=site+slot.CALL_BYTES[isa], displacement=disp,
                                      operand=operand.hex(), caller_sha256=hashlib.sha256(caller).hexdigest()))
                entries.append(dict(name=APPEND, fork=fork, profile=profile, address=leaf, bias=bias,
                                    calls=calls, code_bytes=len(body), fetch_bytes=len(code),
                                    body_sha256=hashlib.sha256(code).hexdigest()))
                if bodies and app:
                    ref = (0x29c2b8 if preset == "mainnet" else 0x28b8) + 16 * (fork == "gloas")
                    blob += struct.pack("<QQQ", FIXED[preset][index], ref, len(code)) + code
            if bodies and app:
                (directory / f"append-pending-deposit-{preset}-{profile}.bin").write_bytes(blob)
        for name in (APPEND,):
            if name in syms:
                ac.require({x["address"] for x in entries if x["name"] == name} == syms[name],
                           f"{path}: unbound {name}")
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
