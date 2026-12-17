#!/usr/bin/env python3
"""Bind the Bellatrix merge check and the optional PoW arguments in on_block."""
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


CALLERS = {"lantern_validate_merge_block": ("lantern_on_block",)}


def wrapper(isa, preset, caller, which):
    if isa == "x86_64":
        args = ("488b3c2431c0498d752849837d1000480f44f0"
                "498d958800000049837d1800480f44d0488d8b28010000")
        result = "4885c00f8541060000"
    elif isa == "arm64":
        args = ("e00319aac90a40f9c1a200913f0100f121109f9a"
                "c90e40f9c22202913f0100f142109f9a63a20491")
        result = "c02900b5" if preset == "mainnet" else "c02700b5"
    else:
        args = ("5e8583320a01b3325000b302504093058a02b3f55500"
                "83328a01b3325000b302504013068a083376560093868412")
        result = "6314055c" if preset == "mainnet" else "6314055a"
    return bytes.fromhex(args), bytes.fromhex(result)


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "bellatrix", name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    branches = [
        (20, 280), (28, 280), (36, 280), (44, 280), (48, 272), (52, 272),
        (64, 272), (76, 272), (88, 272), (100, 272), (112, 272), (124, 272),
        (136, 272), (148, 272), (160, 272), (164, 212), (176, 272), (180, 212),
        (192, 272), (196, 212), (208, 272), (220, 344), (224, 272), (236, 344),
        (240, 272), (252, 344), (256, 272), (268, 344), (304, 272), (316, 272),
        (328, 272), (340, 272),
    ]
    expected = [(i, f".local+0x{to:x}", "R_RISCV_BRANCH") for i, to in branches]
    ac.require(relocs == expected, f"{name}: unexpected local transfers")
    data = bytearray(code)
    for i, to in branches:
        op, = struct.unpack_from("<I", code, i)
        ac.require(op & 0xfe000f80 == 0 and op & 0x7f == 0x63,
                   f"{name}: expected unrelocated B-type instruction at {i}")
        delta = to - i
        bits = (((delta >> 12) & 1) << 31 | ((delta >> 5) & 63) << 25 |
                ((delta >> 1) & 15) << 8 | ((delta >> 11) & 1) << 7)
        struct.pack_into("<I", data, i, op | bits)
    ac.check_riscv_instruction_boundaries(data)
    return bytes(data)


def check_bellatrix(directory, target, nm, bodies, all_binaries, callers, body_image, setup, count, stem):
    os_name, isa = target.split("-")
    reports = []
    get_object = cache(archive_object)
    for path, preset, accelerated in profiles(directory, target):
        app = path.name.startswith("lantern-")
        if not app and (not all_binaries or "-bellatrix" not in path.name):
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
            member = "bellatrix"
            obj = get_object(directory, preset, "", member, os_name, isa)
            anchor = "lantern_bellatrix_node_import"

            def address(symbol):
                qualified = symbol.replace("lantern_", "lantern_bellatrix_", 1)
                entry = named(prefix + qualified)
                if isa != "riscv64":
                    expected = named(prefix + anchor) + obj.functions[symbol].offset - obj.functions[anchor].offset
                    ac.require(expected == entry, f"{path}: wrong placement for {qualified}")
                return entry

            for name in callers:
                leaf = address(name)
                sites = []
                for caller in callers[name]:
                    start = address(caller)
                    text = read(start, obj.functions[caller].size)
                    positions = slot.decoded_calls(isa, text, start, leaf)
                    ac.require(len(positions) == count, f"{path}: wrong {caller} sites {positions}")
                    for which, off in enumerate(sorted(positions)):
                        before, after = setup(isa, preset, caller, which)
                        site = start + off
                        resume = site + slot.CALL_BYTES[isa]
                        dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                        ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                                   f"{path}: wrong transfer to {name}")
                        ac.require(off >= len(before) and text[off-len(before):off] == before and
                                   read(resume, len(after)) == after, f"{path}: wrong {caller} setup or reload")
                        sites.append(dict(caller=caller, entry=start, site=site, resume=resume,
                                          displacement=disp, operand=operand.hex()))
                body = body_image(target, preset, name)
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
                    (directory / f"{stem}-{preset}-{profile}.bin").write_bytes(body)
                entries.append(dict(name=name, profile=profile, address=leaf, bias=bias, calls=sites, member=member,
                                    body_sha256=hashlib.sha256(body).hexdigest()))
        for name in callers:
            if name in syms:
                ac.require({x["address"] for x in entries if x["name"] == name} == syms[name],
                           f"{path}: unbound {name}")
        reports.append(dict(binary=path.name, sha256=hashlib.sha256(raw).hexdigest(), target=target,
                            preset=preset, bindings=entries))
    ac.require(reports, f"no linked products for {target}")
    return reports


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    return check_bellatrix(directory, target, nm, bodies, all_binaries, CALLERS, image, wrapper, 1,
                       "validate-merge-block")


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
