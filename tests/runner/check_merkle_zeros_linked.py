#!/usr/bin/env python3
"""Check each genesis zero-root body, read-only table and call at its linked address."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
import check_node_store_slot_linked as slot
from check_get_seed_linked import function_image, profiles, signed_call, sign_extend
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader, readonly_mappings
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses

from check_node_pending_linked import link_local_branches
from functools import cache
import struct

LEAF = "lantern_merkle_zeros"
FORKS = ("phase0",)


def zero_roots():
    root = bytes(32)
    table = bytearray()
    for _ in range(40):
        table.extend(root)
        root = hashlib.sha256(root + root).digest()
    return bytes(table)


def check_adapter(isa, caller, start, site, path):
    # The output begins just past the 1288-byte deposit frontier.
    # Decode the first argument from the actual relocated instruction pair.
    setup, after = {
        "x86_64": ("488b7c241848c70700000000488db708050000", "4531ff"),
        "arm64": ("9f0300f909a180d28103098b", "180080d2"),
        "riscv64": ("23300d0093028050b3055d00", "014b"),
    }[isa]
    before = bytes.fromhex(setup)
    end = site + slot.CALL_BYTES[isa]
    at = site - (7 if isa == "x86_64" else 8)
    ac.require(at >= len(before) and caller[at-len(before):at] == before,
               f"{path}: wrong zero-root output pointer")
    ac.require(caller[end:end + len(after)//2] == bytes.fromhex(after),
               f"{path}: wrong initializer continuation")
    if isa == "x86_64":
        ac.require(caller[at:at+3] == b"\x48\x8d\x3d", f"{path}: expected LEA rdi")
        return start + site + struct.unpack_from("<i", caller, at+3)[0]
    hi, lo = struct.unpack_from("<II", caller, at)
    if isa == "riscv64":
        ac.require(hi & 0xfff == 0x517 and lo & 0xfffff == 0x50513, f"{path}: expected AUIPC/ADDI a0")
        return start + at + sign_extend(hi & 0xfffff000, 32) + sign_extend(lo >> 20, 12)
    if hi == 0xd503201f and lo & 0x9f00001f == 0x10000000:
        return start + at + 4 + sign_extend(((lo >> 5 & 0x7ffff) << 2) | (lo >> 29 & 3), 21)
    ac.require(hi & 0x9f00001f == 0x90000000 and lo & 0xffc003ff == 0x91000000,
               f"{path}: expected ADRP/ADD x0")
    pages = sign_extend(((hi >> 5 & 0x7ffff) << 2) | (hi >> 29 & 3), 21)
    return ((start + at) & ~4095) + pages * 4096 + ((lo >> 10) & 4095)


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
        constants = mapped_reader(raw, tuple(readonly_mappings(raw, os_name)), path)
        syms = symbol_addresses(path, nm)

        def named(name):
            choices = syms.get(name, ())
            ac.require(len(choices) == 1, f"{path}: expected one {name}")
            return next(iter(choices))

        entries = []
        for prefix in (("", "lx_") if app and isa != "riscv64" else (("lx_" if accelerated else ""),)):
            profile = "lx" if prefix else "scalar"
            blob = bytearray()
            for fork in FORKS:
                stem = (prefix if app else "") + "lantern_" + fork + "_"
                obj = objects(directory, preset, prefix, fork, os_name, isa)
                leaf = named(stem + "initialize_beacon_state_from_eth1") - obj.functions["lantern_initialize_beacon_state_from_eth1"].offset + obj.functions[LEAF].offset
                if isa == "riscv64":
                    leaf = named(LEAF)
                expected, relocs = function_image(target, preset, fork, LEAF)
                ac.require(isa == "riscv64" or not relocs, f"{path}: unexpected relocation")
                body = link_local_branches(expected, relocs)
                if isa == "riscv64":
                    ac.check_riscv_instruction_boundaries(body)
                code = read(leaf, len(body))
                ac.require(code[:len(body)] == body, f"{path}: {stem}merkle_zeros bytes")
                ac.require(isa == "x86_64" or leaf % (2 if isa == "riscv64" else 4) == 0, f"{path}: code alignment")
                ac.require(isa != "x86_64" or 0 < leaf < 2**47 - len(code), f"{path}: noncanonical PC")
                bias = 0x80000000 if isa == "riscv64" and leaf < 0x80000000 else 0
                if isa == "riscv64":
                    ac.require(0x80000000 <= leaf+bias <= 0x100000000-len(code), f"{path}: Sail RAM")
                calls = []
                callers = ["initialize_beacon_state_from_eth1"]
                for name in callers:
                    fn = obj.functions["lantern_" + name]
                    start = named(stem + name)
                    ac.require(isa == "riscv64" or start - leaf == fn.offset - obj.functions[LEAF].offset,
                               f"{path}: caller placement {stem}{name}")
                    caller = read(start, fn.size)
                    sites = slot.decoded_calls(isa, caller, start, leaf)
                    ac.require(len(sites) == 1, f"{path}: {stem}{name} calls at {sites}")
                    addr = check_adapter(isa, caller, start, sites[0], path)
                    table = constants(addr, 1280)
                    ac.require(addr % 8 == 0 and table == zero_roots(), f"{path}: incorrect zero-root table")
                    site = start + sites[0]
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == leaf and (isa != "riscv64" or (site+disp) % 2 == 0),
                               f"{path}: wrong Merkle zero-root target")
                    calls.append(dict(caller=stem + name, entry=start, site=site, target=dest,
                                      resume=site+slot.CALL_BYTES[isa], displacement=disp,
                                      operand=operand.hex(), caller_sha256=hashlib.sha256(caller).hexdigest()))
                entries.append(dict(name=LEAF, fork=fork, profile=profile, address=leaf, bias=bias,
                                    table=addr, table_sha256=hashlib.sha256(table).hexdigest(),
                                    calls=calls, code_bytes=len(body), fetch_bytes=len(code),
                                    body_sha256=hashlib.sha256(code).hexdigest()))
                if bodies and app:
                    blob += struct.pack("<Q", len(code)) + code + table
            if bodies and app:
                (directory / f"merkle-zeros-{preset}-{profile}.bin").write_bytes(blob)
        for name in (LEAF,):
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
