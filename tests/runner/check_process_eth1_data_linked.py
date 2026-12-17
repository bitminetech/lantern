#!/usr/bin/env python3
"""Check each Eth1 vote body and direct call at its linked address."""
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

VOTE = "lantern_process_eth1_data"
FORKS = ac.FORKS
FIXED = {
    "mainnet": (0x2901e8, 0x29c258, 0x29c268, 0x29c288, 0x29c288, 0x29c2e8, 0x29c4e8, 0x2fd740),
    "minimal": (0x1be8, 0x2858, 0x2868, 0x2888, 0x2888, 0x28e8, 0x2968, 0x3948),
}


def check_adapter(isa, caller, site, name, fork, path):
    # process_block restores scratch size and passes the state, body,
    # configuration, scratch and result before inspecting status and result.
    variant = 0 if fork == "phase0" else 2 if fork == "gloas" else 1
    pre, posts = {
        "arm64": ("e00313aae10319aae20316aae30317aae40318aa",
                  ("c00100b5090340f9690100b5", "000300b5090340f9a90200b5", "200300b5090340f9c90200b5")),
        "riscv64": ("23b08a012685de855286d6865a87",
                    ("15e583320b0063920202", "39e583320b0063930204", "21e983320b0063940204")),
        "x86_64": ("498945004889df4c89fe4c89e24c89e94d89f0",
                   ("4885c0753049833e007528", "4885c0755c49833e007554", "4885c0756149833e007559")),
    }[isa]
    post = posts[variant]
    nxt = site + slot.CALL_BYTES[isa]
    ac.require(site >= len(pre)//2 and caller[site-len(pre)//2:site] == bytes.fromhex(pre),
               f"{path}: wrong Eth1 vote arguments in {name}")
    ac.require(caller[nxt:nxt+len(post)//2] == bytes.fromhex(post),
               f"{path}: wrong continuation in {name}")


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
            blob = bytearray()
            for index, fork in enumerate(FORKS):
                stem = (prefix if app else "") + "lantern_" + fork + "_"
                obj = objects(directory, preset, prefix, fork, os_name, isa)
                leaf = named(stem + "process_eth1_data")
                expected, relocs = function_image(target, preset, fork, VOTE)
                ac.require(isa == "riscv64" or not relocs, f"{path}: unexpected relocation")
                body = link_local_branches(expected, relocs)
                if isa == "riscv64":
                    ac.check_riscv_instruction_boundaries(body)
                code = read(leaf, len(body))
                ac.require(code[:len(body)] == body, f"{path}: {stem}process_eth1_data bytes")
                ac.require(isa == "x86_64" or leaf % 4 == 0, f"{path}: code alignment")
                ac.require(isa != "x86_64" or 0 < leaf < 2**47 - len(code), f"{path}: noncanonical PC")
                bias = 0x80000000 if isa == "riscv64" and leaf < 0x80000000 else 0
                if isa == "riscv64":
                    ac.require(0x80000000 <= leaf+bias <= 0x100000000-len(code), f"{path}: Sail RAM")
                calls = []
                callers = ["process_block"]
                for name in callers:
                    fn = obj.functions["lantern_" + name]
                    start = named(stem + name)
                    ac.require(isa == "riscv64" or start - leaf == fn.offset - obj.functions[VOTE].offset,
                               f"{path}: caller placement {stem}{name}")
                    caller = read(start, fn.size)
                    sites = slot.decoded_calls(isa, caller, start, leaf)
                    ac.require(len(sites) == 1, f"{path}: {stem}{name} calls at {sites}")
                    check_adapter(isa, caller, sites[0], name, fork, path)
                    site = start + sites[0]
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == leaf and (isa != "riscv64" or (site+disp) % 2 == 0),
                               f"{path}: wrong Eth1 vote target")
                    calls.append(dict(caller=stem + name, entry=start, site=site, target=dest,
                                      resume=site+slot.CALL_BYTES[isa], displacement=disp,
                                      operand=operand.hex(), caller_sha256=hashlib.sha256(caller).hexdigest()))
                entries.append(dict(name=VOTE, fork=fork, profile=profile, address=leaf, bias=bias,
                                    calls=calls, code_bytes=len(body), fetch_bytes=len(code),
                                    body_sha256=hashlib.sha256(code).hexdigest()))
                if bodies and app:
                    ref = 0x80110 if preset == "mainnet" else 0x1110
                    blob += struct.pack("<QQQ", FIXED[preset][index], ref, len(code)) + code
            if bodies and app:
                (directory / f"process-eth1-data-{preset}-{profile}.bin").write_bytes(blob)
        for name in (VOTE,):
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
