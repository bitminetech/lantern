#!/usr/bin/env python3
"""Bind the two-view search, including prune’s selection and both strides."""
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


ROOT = "lantern_seen_known"
CALLERS = ("lantern_seen_prune",)


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    branches = [(8, 24), (84, 96), (104, 124), (108, 136), (120, 4), (132, 4), (140, 4)]
    from check_sha256_at_linked import patch_local
    ac.require(relocs == [(i, f".local+{to:#x}", "R_RISCV_BRANCH") for i, to in branches],
               f"{name}: unexpected branch destinations")
    data = bytearray(code)
    for i, to in branches:
        patch_local(data, i, "R_RISCV_BRANCH", to)
    ac.check_riscv_instruction_boundaries(data)
    return bytes(data)


def wrapper(isa, preset):
    # Store.blocks and Seen.blocks views, with the two hash fields of
    # Store.blocks selected instead for a payload. Check the key copy,
    # split, total, both strides, output and missing-index comparison.
    size = 576 if preset == "mainnet" else 328
    if isa == "x86_64":
        stride = struct.pack("<I", size)
        before = bytes.fromhex("4c8b8510010000 488bbd08010000 4801ef 488d742420 4c894630 48c74628") + stride
        before += bytes.fromhex("49833c2403 741a 4c8b4b30 488b5328 4801da 4d8d542418 48c7463830000000 eb1e"
                                "488d97e0000000 4881c7b0000000 4d89c1 4d8d542438 48c74638") + stride
        before += bytes.fromhex("4d85c0 480f44fa 4d01c8 4c894620 498b02 488906 498b4208 48894608"
                                "498b4210 48894610 498b4218 48894618 488d4e40")
        return bytes.fromhex("535541544155415641574883ec78"), before, bytes.fromhex("48837c2460ff 742b")
    if isa == "arm64":
        before = bytes.fromhex("808640f9 888a40f9 8002008b e1830191") + slot.u32(0xd2800009 | size << 5)
        before += bytes.fromhex("281800f9 291400f9 7f0d00f1 e0000054 621640f9 6a1a40f9 6202028b"
                                "2c630091 090680d2 05000014 02800391 00c00291 ea0308aa 2ce30091"
                                "1f0100f1 4000809a 08010a8b 281000f9 291c00f9 892940a9 292800a9"
                                "892941a9 292801a9 23000191")
        return bytes.fromhex("fd7bb5a9 fd030091"), before, bytes.fromhex("e95340f9 3f0500b1 80010054")
    before = bytes.fromhex("03370911 03358910 4a95 8a85") + slot.u32(0x793 | size << 20)
    before += bytes.fromhex("98f9 9cf5 638b7200 03b80403 9074 2696 93888b01 93070003 01a8"
                            "1306050e 1305050b 3a88 93888b03 11e3 3285 4297 98f1 9cfd"
                            "03b30800 23b06500 03b38800 23b46500 03b30801 23b86500"
                            "03b38801 23bc6500 93860504")
    return bytes.fromhex("717186e8"), before, bytes.fromhex("0663 fd53 63087302")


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
                ac.require(len(positions) == 1, f"{path}: wrong {caller} sites {positions}")
                frame, before, after = wrapper(isa, preset)
                ac.require(text.startswith(frame), f"{path}: wrong prune frame")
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
