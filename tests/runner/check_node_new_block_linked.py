#!/usr/bin/env python3
"""Bind the block reservation and the index-to-entry calculation."""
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


ROOT = "lantern_node_new_block"
CALLERS = {"lantern_node_event": 2, "lantern_node_response": 1, "lantern_node_publish_done": 1}


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    branches = [(16, 44, 0x00638063), (28, 52, 0x000e0063), (40, 16, 0x63)]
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


def wrapper(isa, caller):
    # The publish path reuses its existing index slot at S7 (x86) or L.
    if caller == "lantern_node_publish_done":
        if isa == "x86_64":
            return (bytes.fromhex("4889df 488d3424"),
                    bytes.fromhex("488b0424 488b7b40 4801df 4869c8f8000000 4801cf 4889fa"))
        if isa == "arm64":
            return (struct.pack("<II", 0xaa1303e0, 0x910183e1),
                    struct.pack("<5I", 0xf94033e0, 0xf9402269, 0x8b090269, 0xd2801f0b, 0x9b0b2401))
        return (struct.pack("<HH", 0x8526, 0x858a),
                struct.pack("<HIHIIHH", 0x6502, 0x0404b283, 0x92a6, 0x0f800313, 0x02a30333, 0x929a, 0x8b96))
    response = caller == "lantern_node_response"
    # The two event paths use L+40 and the response path uses L+48.
    # Reconstruct node + node.blocks.offset + index * 248 before use.
    if isa == "x86_64":
        slot = "50" if response else "48"
        return (bytes.fromhex("4889df 488d7424" + slot),
                bytes.fromhex("488b4424" + slot + " 488b7b40 4801df 4869c8f8000000 4801cf"))
    if isa == "arm64":
        return (struct.pack("<II", 0xaa1303e0, 0x910243e1 if response else 0x910223e1),
                struct.pack("<5I", 0xf9404be0 if response else 0xf94047e0, 0xf9402269,
                            0x8b090269, 0xd2801f0b, 0x9b0b241c if response else 0x9b0b2409))
    return (struct.pack("<HH", 0x8526, 0x180c if response else 0x102c),
            struct.pack("<HIHIIH", 0x7542 if response else 0x7522, 0x0404b283, 0x92a6,
                        0x0f800313, 0x02a30333, 0x929a))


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
            member = "common"
            obj = get_object(directory, preset, "", member, os_name, isa)
            name = ROOT
            anchor = slot.ANCHOR

            def address(symbol):
                if isa == "riscv64":
                    return named(symbol)
                return named(prefix + anchor) + obj.functions[symbol].offset - obj.functions[anchor].offset

            leaf = address(name)
            sites = []
            for caller in CALLERS:
                start = address(caller)
                text = read(start, obj.functions[caller].size)
                positions = slot.decoded_calls(isa, text, start, leaf)
                ac.require(len(positions) == CALLERS[caller], f"{path}: wrong {caller} sites {positions}")
                before, after = wrapper(isa, caller)
                for off in positions:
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
                stem = name.removeprefix("lantern_").replace("_", "-")
                (directory / f"{stem}-{preset}-{profile}.bin").write_bytes(body)
            entries.append(dict(name=name, profile=profile, address=leaf, bias=bias, calls=sites, member=member,
                                body_sha256=hashlib.sha256(body).hexdigest()))
        for name in (ROOT,):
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
