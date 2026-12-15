#!/usr/bin/env python3
"""Bind both Gloas RLP headers and all four placement adapters."""
import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
import check_node_store_slot_linked as slot
from check_get_seed_linked import function_image, profiles, signed_call
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses


HEAD = "lantern_rlp_head"
PREFIX = "lantern_rlp_prefix"
STRING = "lantern_rlp_string"
TRIE = "lantern_trie_node"
HASH = "lantern_compute_execution_block_hash"
CALLERS = {HEAD: (STRING,), PREFIX: (TRIE, HASH)}


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "gloas", name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    branches = [(20, 32, 0x01d2f063), (28, 60, 0x00000063)]
    ac.require(relocs == [(i, f".local+0x{to:x}", "R_RISCV_BRANCH")
                          for i, to, op in branches],
               f"{name}: unexpected local branches")
    data = bytearray(code)
    for i, to, op in branches:
        ac.require(struct.unpack_from("<I", code, i)[0] == op, f"{name}: wrong branch at {i}")
        delta = to - i
        bits = (((delta >> 12) & 1) << 31 | ((delta >> 5) & 63) << 25 |
                ((delta >> 1) & 15) << 8 | ((delta >> 11) & 1) << 7)
        struct.pack_into("<I", data, i, op | bits)
    ac.check_riscv_instruction_boundaries(data)
    return bytes(data)


def wrapper(isa, caller, index):
    # Bind base selection, request stores, the two stack arguments, the
    # cursor load, the forward/backward copy and the saved withdrawal end.
    saved = caller == HASH and index == 0
    if isa == "x86_64":
        if caller == STRING:
            setup = "ba80000000 4889742410 4889542418 48897c2438 488d7c2410 488d742420"
            copy = "488b4c2420 488b7c2438 488d742438 4829ce f3a4 4889f8"
        else:
            if caller == TRIE:
                setup = "bac0000000 4889742440 4889542448 48897c2468 488d7c2440 488d742450"
                copy = "488b4c2450 488b7c2468 488d742468"
            else:
                setup = ("bac0000000 4889b424c0000000 48899424c8000000 4889bc24e8000000 "
                         "488dbc24c0000000 488db424d0000000")
                copy = "488b8c24d0000000 488bbc24e8000000 488db424e8000000"
            copy += " 4883e918 4801cf 48f7d9 4889f8 4829ce f3a4"
    elif isa == "arm64":
        if caller == STRING:
            setup = "021080d2 e10b02a9 e02700f9 e0830091 e1c30091"
            copy = "e91b40f9 e02740f9 ea230191"
        elif caller == TRIE:
            setup = "021880d2 e10b08a9 e05700f9 e0030291 e1430291"
            copy = "e94b40f9 e05740f9 eaa30291"
        else:
            setup = "021880d2 e10b10a9 e09700f9 " + ("ee9b00f9 " if saved else "") + "e0030491 e1430491"
            copy = "e98b40f9 e09740f9 eaa30491"
        if caller != STRING:
            copy += " 296100d1 0000098b e90309cb"
        copy += " 4a0109cb eb0300aa 4c154038 6c150038 290500f1 a1ffff54"
        copy += " e0030baa" if caller == STRING else " ee9b40f9" if saved else ""
    else:
        if caller == STRING:
            setup = "13060008 2ee8 32ec 2afc 0808 0c10"
            copy = "8272 6275 13038103"
        elif caller == TRIE:
            setup = "1306000c 2ef0 32f4 aae4 0810 0c18"
            copy = "c272 2665 13038104"
        else:
            setup = "1306000c 2ef1 32f5 aae5 " + ("f2e9 " if saved else "") + "0811 0c19"
            copy = "ca72 2e65 1303810c"
        if caller != STRING:
            copy += " a112 1695 b3025040"
        copy += " 33035340 aa83 034e0300 2380c301 0503 8503 fd12 e39902fe"
        copy += " 1e85" if caller == STRING else " 4e6e" if saved else ""
    return bytes.fromhex(setup), bytes.fromhex(copy)


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    os_name, isa = target.split("-")
    reports = []
    get_object = cache(archive_object)
    for path, preset, accelerated in profiles(directory, target):
        app = path.name.startswith("lantern-")
        if not app and (not all_binaries or "-gloas" not in path.name):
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
            member = "gloas"
            obj = get_object(directory, preset, "", member, os_name, isa)
            anchor = "lantern_gloas_node_import"

            def address(symbol):
                if isa == "riscv64":
                    return named(symbol)
                return named(prefix + anchor) + obj.functions[symbol].offset - obj.functions[anchor].offset

            for name in CALLERS:
                leaf = address(name)
                sites = []
                for caller in CALLERS[name]:
                    start = address(caller)
                    text = read(start, obj.functions[caller].size)
                    positions = slot.decoded_calls(isa, text, start, leaf)
                    ac.require(len(positions) == (2 if caller == HASH else 1), f"{path}: wrong {caller} sites {positions}")
                    for index, off in enumerate(sorted(positions)):
                        before, after = wrapper(isa, caller, index)
                        site = start + off
                        resume = site + slot.CALL_BYTES[isa]
                        dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                        ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                                   f"{path}: wrong transfer to {name}")
                        ac.require(off >= len(before) and text[off-len(before):off] == before and
                                   read(resume, len(after)) == after, f"{path}: wrong {caller} setup or reload")
                        sites.append(dict(caller=caller, entry=start, site=site, resume=resume,
                                          displacement=disp, operand=operand.hex()))
                body = image(target, preset, name)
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
                    stem = "rlp-header-" + name.removeprefix("lantern_rlp_")
                    (directory / f"{stem}-{preset}-{profile}.bin").write_bytes(body)
                entries.append(dict(name=name, profile=profile, address=leaf, bias=bias, calls=sites, member=member,
                                    body_sha256=hashlib.sha256(body).hexdigest()))
        for name in CALLERS:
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
