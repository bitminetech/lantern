#!/usr/bin/env python3
"""Bind the exit queue to both callers, its fork-specific churn limit and all nested calls."""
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
from check_sr_hash_linked import callers

from check_balance_churn_linked import root_image
from check_total_active_balance_link import CHAIN, relocated
from functools import cache
import struct

FN = "lantern_compute_exit_epoch_and_update_churn"
FORKS = ("electra", "fulu", "gloas")


def limits(fork):
    if fork == "gloas":
        return ("lantern_get_exit_churn_limit",)
    return ("lantern_get_activation_exit_churn_limit", "lantern_get_balance_churn_limit")


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    os_name, isa = target.split("-")
    reports = []
    objects = cache(archive_object)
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
            chunks = {}
            offsets = []
            for fork in FORKS:
                stem = (prefix if app else "") + "lantern_" + fork + "_"
                obj = objects(directory, preset, prefix, fork, os_name, isa)
                chain = (FN,) + limits(fork) + tuple(CHAIN)
                addresses = [named(stem + n.removeprefix("lantern_")) for n in chain]
                entry = addresses[0]
                distances = {"arm64": (304, 384), "x86_64": (320, 400), "riscv64": (320, 384)}
                ac.require(addresses[1] - entry == distances[isa][fork == "gloas"],
                           f"{path}: wrong churn limit placement")
                origin = entry - obj.functions[FN].offset
                inbound = callers(target, preset, fork, stem, named, syms, obj, origin, read,
                                  entry, ["initiate_validator_exit", "process_withdrawal_request"])
                spans, edges = [], []
                for i, (name, addr) in enumerate(zip(chain, addresses, strict=True)):
                    image, relocs = function_image(target, preset, fork, name)
                    dest = addresses[i+1] if i+1 < len(chain) else None
                    helper = chain[i+1] if dest is not None else None
                    patch = relocated if name in CHAIN else root_image
                    code, calls = patch(isa, image, relocs, addr, dest, helper)
                    actual = read(addr, len(code) + (2 if isa == "riscv64" else 0))
                    ac.require(actual[:len(code)] == code, f"{path}: wrong bytes for {stem}{name}")
                    if name not in CHAIN:
                        site, = [s for s, callee, _ in relocs if callee == helper]
                        decoded, displacement, _ = signed_call(isa, read, addr, site)
                        ac.require(decoded == dest and (isa != "riscv64" or addr+site+displacement == dest),
                                   f"{path}: wrong destination for {helper}")
                    ac.require(addr not in chunks, f"{path}: overlapping entries")
                    ac.require(isa == "x86_64" or addr % 4 == 0, "unaligned code")
                    chunks[addr] = actual
                    spans.append(dict(name=name, address=addr, size=len(code), fetch_size=len(actual),
                                      sha256=hashlib.sha256(actual).hexdigest()))
                    edges.extend(calls)
                offsets.append(entry)
                entries.append(dict(name=FN, fork=fork, profile=profile, address=entry, calls=inbound,
                                    code=spans, transfers=edges))
            ranges = sorted((a, a+len(b)) for a,b in chunks.items())
            ac.require(all(a[1] <= b[0] for a,b in zip(ranges, ranges[1:])), "overlapping code spans")
            start = ranges[0][0] & ~4095
            end = ranges[-1][1]
            ac.require(0 < end-start < 0x10000000, "invalid mapping extent")
            ac.require(isa != "x86_64" or end < 2**47, "noncanonical image")
            if isa == "riscv64":
                slide = max(0, 0x80000000-start)
                ac.require(0x80000000 <= start+slide and end+slide <= 0x100000000, "outside Sail RAM")
                for binding in entries:
                    binding["sail_text_slide"] = slide
            if bodies and app:
                region = bytearray(end-start)
                for addr, code in chunks.items():
                    region[addr-start:addr-start+len(code)] = code
                header = struct.pack("<QQQQ", len(region), *(p-start for p in offsets))
                (directory / f"exit-churn-update-{preset}-{profile}.bin").write_bytes(header + region)
        if FN in syms:
            ac.require({x["address"] for x in entries} == syms[FN], f"{path}: unbound {FN}")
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
