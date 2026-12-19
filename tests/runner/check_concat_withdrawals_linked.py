#!/usr/bin/env python3
"""Bind each linked helper and check that inlined withdrawal paths make no transfers to it."""
import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
import check_node_store_slot_linked as slot
from check_sha256_at_linked import patch_local
from check_get_seed_linked import function_image, profiles
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses


LEAF = "lantern_concat_withdrawals"
FORKS = ("capella", "deneb", "electra", "fulu", "gloas")


@cache
def image(target, preset, fork, name):
    body, relocs = function_image(target, preset, fork, name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return body
    jumps = [(40, 108), (116, 184)]
    expected = [(i, f".local+{to:#x}", "R_RISCV_BRANCH")
                for i, to in jumps]
    ac.require(relocs == expected, f"{name}: unexpected local branch targets")
    code = bytearray(body)
    for (i, _, kind), (_, to) in zip(relocs, jumps):
        patch_local(code, i, kind, to)
    ac.check_riscv_instruction_boundaries(code)
    return bytes(code)


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    name = LEAF
    os_name, isa = target.split("-")
    reports = []
    get_object = cache(archive_object)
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
            forks = FORKS
            anchors = {f: named(prefix + f"lantern_{f}_get_validators_sweep_withdrawals") for f in forks}
            for member in forks:
                obj = get_object(directory, preset, "", member, os_name, isa)
                anchor = f"lantern_{member}_get_validators_sweep_withdrawals"
                if isa == "riscv64":
                    values = sorted(syms[name])
                    ac.require(len(values) == len(forks), f"{path}: {name} multiplicity")
                    leaf = values[sorted(anchors.values()).index(anchors[member])]
                else:
                    leaf = anchors[member] + obj.functions[name].offset - obj.functions[anchor].offset
                start = anchors[member]
                text = read(start, obj.functions[anchor].size)
                ac.require(not slot.decoded_calls(isa, text, start, leaf),
                           f"{path}: unexpected {anchor} transfer to {name}")
                # Inlined builder paths must have no remaining transfers to this helper.
                if member == "gloas":
                    for operation in ("get_builders_sweep_withdrawals",):
                        caller = "lantern_gloas_" + operation
                        start = named(prefix + caller)
                        text = read(start, obj.functions[caller].size)
                        ac.require(not slot.decoded_calls(isa, text, start, leaf),
                                   f"{path}: unexpected {caller} transfer to {name}")
                sites = []
                if member in FORKS[2:]:
                    caller = f"lantern_{member}_get_pending_partial_withdrawals"
                    start = named(prefix + caller)
                    text = read(start, obj.functions[caller].size)
                    ac.require(not slot.decoded_calls(isa, text, start, leaf),
                               f"{path}: unexpected {caller} transfer to {name}")
                body = image(target, preset, member, name)
                ac.require(read(leaf, len(body)) == body, f"{path}: {prefix}{name} bytes differ")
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
                    stem = name.removeprefix("lantern_").replace("_", "-")
                    (directory / f"{stem}-{preset}-{profile}.bin").write_bytes(body)
                entries.append(dict(name=name, profile=profile, address=leaf, bias=bias, calls=sites, member=member,
                                    body_sha256=hashlib.sha256(body).hexdigest()))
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
