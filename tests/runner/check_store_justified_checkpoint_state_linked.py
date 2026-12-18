#!/usr/bin/env python3
"""Check each justified checkpoint body and direct call at its linked address."""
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

UPDATE = "lantern_store_justified_checkpoint_state"
FORKS = ac.FORKS
FIXED = {
    "mainnet": (0x2901e8, 0x29c258, 0x29c268, 0x29c288, 0x29c288, 0x29c2e8, 0x29c4e8, 0x2fd740),
    "minimal": (0x1be8, 0x2858, 0x2868, 0x2888, 0x2888, 0x28e8, 0x2968, 0x3948),
}


def check_adapter(isa, caller, site, name, index, path):
    width = slot.CALL_BYTES[isa]
    if name == "get_forkchoice_store":
        pre, post = {
            "x86_64": ("4c89ff4889de", "4881c488000000415f41"),
            "arm64": ("e00318aae10313aa", "fb7345a9f96b44a9f763"),
            "riscv64": ("5a85a685", "c660e6640679a679467a"),
        }[isa]
        before, after = site, site + width
    else:
        # Check the two argument moves, every fork test, and all jumps to
        # the common status-preserving epilogue. Calls are decoded separately.
        pre, post, stride, last, test, resume = {
            "x86_64": ("4989c24889ef4c89ee", "4881c448010000415f415e415d415c5d5bc3", 13, 85,
                       "4983fa017307", "eb534983fa027307eb464983fa037307eb394983fa047307"
                       "eb2c4983fa057307eb1f4983fa067307eb124983fa077307eb05"),
            "arm64": ("ef0300aae00314aae10316aa", "fb7345a9f96b44a9f763", 16, 104,
                      "ff0500f162000054", "1a000014ff0900f16200005416000014ff0d00f162000054"
                      "12000014ff1100f1620000540e000014ff1500f1620000540a000014ff1900f162000054"
                      "06000014ff1d00f16200005402000014"),
            "riscv64": ("aa8f4a85d285", "9270b274", 16, 106,
                        "054f63f7ef01", "ada0094f63f7ef01a9a80d4f63f7ef01a9a0114f63f7ef01"
                        "2da8154f63f7ef012da0194f63f7ef0129a81d4f63f7ef0129a0"),
        }[isa]
        offsets = [stride*i for i in range(7)] + [last]
        base = site - offsets[index]
        jumps = b"".join(caller[base+a+width:base+b] for a, b in zip(offsets, offsets[1:]))
        ac.require(jumps.hex() == resume, f"{path}: node fork dispatch")
        before, after = base, base + last + width
        pre += test
    ac.require(caller[before-len(pre)//2:before].hex() == pre and
               caller[after:after+len(post)//2].hex() == post, f"{path}: {name} adapter")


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
                leaf = named(stem + "store_justified_checkpoint_state")
                expected, relocs = function_image(target, preset, fork, UPDATE)
                ac.require(isa == "riscv64" or not relocs, f"{path}: unexpected relocation")
                body = link_local_branches(expected, relocs)
                if isa == "riscv64":
                    ac.check_riscv_instruction_boundaries(body)
                code = read(leaf, len(body))
                ac.require(code[:len(body)] == body, f"{path}: {stem}store_justified_checkpoint_state bytes")
                ac.require(isa == "x86_64" or leaf % 4 == 0, f"{path}: code alignment")
                ac.require(isa != "x86_64" or 0 < leaf < 2**47 - len(code), f"{path}: noncanonical PC")
                bias = 0x80000000 if isa == "riscv64" and leaf < 0x80000000 else 0
                if isa == "riscv64":
                    ac.require(0x80000000 <= leaf+bias <= 0x100000000-len(code), f"{path}: Sail RAM")
                calls = []
                common = objects(directory, preset, "", "common", os_name, isa)
                for name in ("get_forkchoice_store", "node_run"):
                    node = name == "node_run"
                    fn = (common if node else obj).functions["lantern_" + name]
                    symbol = ((prefix if app else "") + "lantern_" if node else stem) + name
                    start = named(symbol)
                    ac.require(node or isa == "riscv64" or start - leaf == fn.offset - obj.functions[UPDATE].offset,
                               f"{path}: caller placement {symbol}")
                    caller = read(start, fn.size)
                    sites = slot.decoded_calls(isa, caller, start, leaf)
                    ac.require(len(sites) == 1, f"{path}: {stem}{name} calls at {sites}")
                    check_adapter(isa, caller, sites[0], name, index, path)
                    site = start + sites[0]
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == leaf and (isa != "riscv64" or (site+disp) % 2 == 0),
                               f"{path}: wrong justified checkpoint target")
                    calls.append(dict(caller=symbol, entry=start, site=site, target=dest,
                                      resume=site+slot.CALL_BYTES[isa], displacement=disp,
                                      operand=operand.hex(), caller_sha256=hashlib.sha256(caller).hexdigest()))
                entries.append(dict(name=UPDATE, fork=fork, profile=profile, address=leaf, bias=bias,
                                    calls=calls, code_bytes=len(body), fetch_bytes=len(code),
                                    body_sha256=hashlib.sha256(code).hexdigest()))
                if bodies and app:
                    ref = 0x80128 if preset == "mainnet" else 0x1128
                    blob += struct.pack("<QQQ", FIXED[preset][index], ref, len(code)) + code
            if bodies and app:
                (directory / f"store-justified-checkpoint-state-{preset}-{profile}.bin").write_bytes(blob)
        for name in (UPDATE,):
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
