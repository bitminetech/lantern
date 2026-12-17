#!/usr/bin/env python3
"""Check each deposit request body and direct call at its linked address."""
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

REQUEST = "lantern_process_deposit_request"
FORKS = ("electra", "fulu", "gloas")
FIXED = {"mainnet": (0x29c2e8, 0x29c4e8, 0x2fd740), "minimal": (0x28e8, 0x2968, 0x3948)}


def check_adapter(isa, caller, site, fork, preset, path):
    # The caller restores scratch capacity, passes all five pointers,
    # checks status before reading the result and branches on rejection.
    args = bytes.fromhex({
        "arm64": "d80200f9e00313aae10319aae20315aae30316aae40317aa",
        "riscv64": "23306a012685de854e86d2865687",
        "x86_64": "4d897d004889df488b34244c89e24c89e94d89f0",
    }[isa])
    ac.require(site >= len(args) and caller[site-len(args):site] == args,
               f"{path}: wrong deposit arguments for {fork}")
    i = site + slot.CALL_BYTES[isa]
    if isa == "arm64":
        seq = "c01300b5e90240f9691300b5" if fork == "gloas" else "e00c00b5e90240f9890c00b5"
    elif isa == "riscv64":
        seq = "6315052083b20a0063900220" if fork == "gloas" else "631c051283b20a0063970212"
    else:
        seq = ("4885c00f853302000049833e000f8527020000" if fork == "gloas" else
               "4885c00f855e01000049833e000f8552010000")
    if fork == "gloas" and preset == "minimal":
        seq = {"x86_64": "4885c00f853102000049833e000f8525020000",
               "arm64": "801300b5e90240f9291300b5", "riscv64": "6313052083b20a00639e021e"}[isa]
    ac.require(caller[i:i+len(seq)//2] == bytes.fromhex(seq),
               f"{path}: wrong deposit continuation for {fork}: {caller[i:i+20].hex()}")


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
                leaf = named(stem + "process_deposit_request")
                expected, relocs = function_image(target, preset, fork, REQUEST)
                ac.require(isa == "riscv64" or not relocs, f"{path}: unexpected relocation")
                body = link_local_branches(expected, relocs)
                if isa == "riscv64":
                    ac.check_riscv_instruction_boundaries(body)
                code = read(leaf, len(body))
                ac.require(code[:len(body)] == body, f"{path}: {stem}process_deposit_request bytes")
                ac.require(isa == "x86_64" or leaf % 4 == 0, f"{path}: code alignment")
                ac.require(isa != "x86_64" or 0 < leaf < 2**47 - len(code), f"{path}: noncanonical PC")
                bias = 0x80000000 if isa == "riscv64" and leaf < 0x80000000 else 0
                if isa == "riscv64":
                    ac.require(0x80000000 <= leaf+bias <= 0x100000000-len(code), f"{path}: Sail RAM")
                calls = []
                callers = ["apply_parent_execution_payload" if fork == "gloas" else "process_operations"]
                for name in callers:
                    fn = obj.functions["lantern_" + name]
                    start = named(stem + name)
                    ac.require(isa == "riscv64" or start - leaf == fn.offset - obj.functions[REQUEST].offset,
                               f"{path}: caller placement {stem}{name}")
                    caller = read(start, fn.size)
                    sites = slot.decoded_calls(isa, caller, start, leaf)
                    ac.require(len(sites) == 1, f"{path}: {stem}{name} calls at {sites}")
                    check_adapter(isa, caller, sites[0], fork, preset, path)
                    site = start + sites[0]
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == leaf and (isa != "riscv64" or (site+disp) % 2 == 0),
                               f"{path}: wrong deposit request target")
                    calls.append(dict(caller=stem + name, entry=start, site=site, target=dest,
                                      resume=site+slot.CALL_BYTES[isa], displacement=disp,
                                      operand=operand.hex(), caller_sha256=hashlib.sha256(caller).hexdigest()))
                entries.append(dict(name=REQUEST, fork=fork, profile=profile, address=leaf, bias=bias,
                                    calls=calls, code_bytes=len(body), fetch_bytes=len(code),
                                    body_sha256=hashlib.sha256(code).hexdigest()))
                if bodies and app:
                    ref = (0x29c2b8 if preset == "mainnet" else 0x28b8) + 16 * (fork == "gloas")
                    blob += struct.pack("<QQQ", FIXED[preset][index], ref, len(code)) + code
            if bodies and app:
                (directory / f"process-deposit-request-{preset}-{profile}.bin").write_bytes(blob)
        for name in (REQUEST,):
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
