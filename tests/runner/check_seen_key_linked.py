#!/usr/bin/env python3
"""Bind Seen key probes and their callers in the common and per-fork objects."""
import argparse
from functools import cache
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
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses


FIND = "lantern_seen_find_key"
ADD = "lantern_seen_add_key"


def callers(fork):
    level = ac.FORKS.index(fork)
    topics = ["beacon_block", "beacon_aggregate_and_proof", "beacon_attestation",
              "voluntary_exit", "proposer_slashing", "attester_slashing"]
    if level >= 1:
        topics.extend(["sync_committee_contribution_and_proof", "sync_committee_message"])
    if 2 <= level <= 6:
        topics.append("blinded_block")
    if level >= 3:
        topics.append("bls_to_execution_change")
    if level in (4, 5):
        topics.append("blob_sidecar")
    if level == 6:
        topics.append("data_column_sidecar")
    if level == 7:
        topics.append("payload_attestation_message")
    return [f"lantern_{fork}_validate_{topic}_gossip" for topic in topics]


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, None, name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    branches = ([(72, 134), (90, 130), (102, 130), (114, 130), (126, 138), (132, 58), (136, 140)]
                if name == FIND else [(66, 74), (72, 52)])
    data = bytearray(code)
    expected = [(i, f".local+{to:#x}", "R_RISCV_RVC_JUMP" if i in (132, 136) or
                 (i == 72 and name == ADD) else "R_RISCV_BRANCH") for i, to in branches]
    ac.require(relocs == expected, f"{name}: local branches differ")
    for i, to in branches:
        patch_local(data, i, dict((p, k) for p, _, k in expected)[i], to)
    ac.check_riscv_instruction_boundaries(data)
    return bytes(data)


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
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
            for member in ("common", *ac.FORKS):
                common = member == "common"
                anchor = "lantern_seen_add_block" if common else f"lantern_{member}_validate_voluntary_exit_gossip"
                base = named(prefix + anchor)
                obj = get_object(directory, preset, "", member, os_name, isa)
                for name in (FIND, ADD):
                    if isa == "riscv64":
                        leaf = max(q for q in syms[name] if q < base)
                    else:
                        leaf = base + obj.functions[name].offset - obj.functions[anchor].offset
                    sites = []
                    for caller in ([] if common else callers(member)):
                        start = named(prefix + caller)
                        text = read(start, obj.functions[caller].size)
                        positions = slot.decoded_calls(isa, text, start, leaf)
                        expected = 2 if name == FIND and caller.endswith("_attester_slashing_gossip") else 1
                        ac.require(len(positions) == expected, f"{path}: wrong {caller} sites {positions}")
                        for off in positions:
                            site = start + off
                            resume = site + slot.CALL_BYTES[isa]
                            dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                            ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                                       f"{path}: wrong transfer to {name}")
                            sites.append(dict(caller=caller, entry=start, site=site, resume=resume,
                                              displacement=disp, operand=operand.hex(), target=dest))
                    body = image(target, preset, name)
                    ac.require(read(leaf, len(body)) == body, f"{path}: {prefix}{name} bytes differ")
                    bias = 0
                    if isa == "riscv64":
                        read(leaf, len(body) + 2)
                        bias = 0 if leaf >= 0x80000000 else 0x80000000
                        ac.require(leaf % 4 == 0 and 0x80000000 <= leaf + bias <= 0x100000000 - len(body) - 2,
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
        for name in (FIND, ADD):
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
