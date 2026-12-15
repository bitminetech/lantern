#!/usr/bin/env python3
"""Bind the Eth1 quantity encoder and its three request-builder calls."""
import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import sys
import struct

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
import check_node_store_slot_linked as slot
from check_get_seed_linked import function_image, profiles, signed_call
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses


QTY = "lantern_e1_qty"
CALLERS = ("lantern_eth_get_block_by_number", "lantern_eth_get_deposit_logs")

# Each call saves the cursor and supplies aligned input and output addresses.
# The copy starts at the end of the output record minus the published length.
SETUP = {
    "x86_64": (("4989ff4c89e0", "4989ff488b0424", "4989ff488b442408"),
               "4889442420488d7c2420488d742428", "488b4c2428488d7424484829ce4c89fff3a4"),
    "arm64": (("f80302aaf33300f9", "f80302aaf43300f9", "f80302aaf53300f9"),
              "e0830191e1a30191", "ea3740f9e923029129010acbe20318aa2b1540384b1400384a0500f1a1ffff54"),
    "riscv64": (("b28c4ae0", "b28c4ee0", "b28c52e0"),
                "0a852c00", "226393028102b3826240668683c3020023007600850205067d13e31903fe"),
}


def linked_body(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    branches = [(20, 28, 0x01d36063), (48, 16, 0x00029063)]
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


def transfer(isa, name, start, text, leaf, read, index, off):
    args, setup, restore = SETUP[isa]
    before = bytes.fromhex(args[index] + setup)
    ac.require(off >= len(before) and text[off - len(before):off] == before,
               f"{name}: incorrect input address sequence")
    site = start + off
    resume = site + slot.CALL_BYTES[isa]
    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
    ac.require(dest == leaf and resume + len(bytes.fromhex(restore)) <= start + len(text), f"{name}: incorrect transfer")
    if isa == "riscv64":
        ac.require((site + disp) % 2 == 0, "odd JALR address")
    if restore:
        after = bytes.fromhex(restore)
        ac.require(read(resume, len(after)) == after, f"{name}: incorrect copy")
    return dict(caller=name, entry=start, site=site, resume=resume,
                displacement=disp, operand=operand.hex())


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
            obj = get_object(directory, preset, prefix, "common", os_name, isa)
            anchor = prefix + slot.ANCHOR
            base = named(anchor) - obj.text_labels[anchor]

            def entry(name):
                if isa == "riscv64":
                    return named(name)
                return base + obj.functions[name].offset

            leaf = entry(QTY)
            sites = []
            for caller in CALLERS:
                at = named(prefix + caller)
                scalar = get_object(directory, preset, "", "common", os_name, isa)
                text = read(at, scalar.functions[caller].size)
                offsets = sorted(slot.decoded_calls(isa, text, at, leaf))
                count = 1 if caller == CALLERS[0] else 2
                ac.require(len(offsets) == count, f"{caller}: expected {count} calls")
                for off in offsets:
                    sites.append(transfer(isa, caller, at, text, leaf, read, len(sites), off))
            name = QTY
            profile = "lx" if prefix or accelerated else "scalar"
            body = linked_body(target, preset, name)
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
                stem = "e1-qty"
                (directory / f"{stem}-{preset}-{profile}.bin").write_bytes(body)
            entries.append(dict(name=name, profile=profile, address=leaf, bias=bias, calls=sites,
                                body_sha256=hashlib.sha256(body).hexdigest()))
        if QTY in syms:
            ac.require({x["address"] for x in entries} == syms[QTY], f"{path}: unbound {QTY}")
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
