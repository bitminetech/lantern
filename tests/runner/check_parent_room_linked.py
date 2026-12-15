#!/usr/bin/env python3
"""Bind the Gloas parent reservation check and both complete query adapters."""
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


CALLERS = {"lantern_parent_room": ("lantern_apply_parent_execution_payload", "lantern_block_room")}


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "gloas", name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


def wrapper(isa, preset, caller):
    # Independent state layout and request-count offsets. Include every read,
    # every stack write and the pointer setup in the check.
    refs = ((0x29c2c8, 0x29c2d8, 0x29c2e8, 0x29c4f8, 0x29d710, 0x29d720)
            if preset == "mainnet" else (0x28c8, 0x28d8, 0x28e8, 0x2978, 0x2d18, 0x2d28))
    fields = [(0, v + k) for v in refs[:-1] for k in (0, 8)] + [(0, refs[-1])]
    fields += [(1, i) for i in (16, 32, 48, 64)]
    base = {"x86_64": 32, "arm64": 96, "riscv64": 0}[isa] + (0 if caller == "lantern_block_room" else 64)
    code = bytearray()
    for i, (arg, offset) in enumerate(fields):
        pos = base + 8*i
        if isa == "x86_64":
            code += (bytes.fromhex("488b46") + bytes([offset]) if arg else
                     bytes.fromhex("488b87") + struct.pack("<I", offset))
            code += (bytes.fromhex("48894424") + bytes([pos]) if pos < 128 else
                     bytes.fromhex("48898424") + struct.pack("<I", pos))
        elif isa == "arm64":
            if offset < 32768:
                code += struct.pack("<I", 0xf9400009 | arg << 5 | offset << 7)
            else:
                code += struct.pack("<III", 0xd2800010 | (offset & 65535) << 5,
                                    0xf2a00010 | (offset >> 16) << 5, 0xf8706809)
            code += struct.pack("<I", 0xf90003e9 | pos << 7)
        else:
            if arg:
                code += struct.pack("<I", 0x5b283 | offset << 20)
            else:
                high = (offset+2048) >> 12
                if high < 32:
                    code += struct.pack("<H", 0x6881 | high << 2)
                else:
                    code += struct.pack("<I", high << 12 | 0x8b7)
                code += struct.pack("<I", 0x88893 | (offset & 4095) << 20)
                code += bytes.fromhex("aa98 83b20800")
            code += struct.pack("<H", 0xe016 | (pos & 56) << 7 | (pos & 448) << 1)
    if isa == "x86_64":
        return code + bytes.fromhex("488d7c24") + bytes([base]), bytes.fromhex("4885c0")
    if isa == "arm64":
        return code + struct.pack("<I", 0x910003e0 | base << 10), b""
    return code + bytes.fromhex("8800" if base else "0a85"), b""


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
                    if isa == "riscv64" and caller == "lantern_block_room":
                        # Each fork has a local block-room symbol. Select the unique one
                        # whose decoded call targets the Gloas helper.
                        size = obj.functions[caller].size
                        candidates = [p for p in syms[caller]
                                      if slot.decoded_calls(isa, read(p, size), p, leaf)]
                        ac.require(len(candidates) == 1, f"{path}: ambiguous {caller}")
                        start = candidates[0]
                    else:
                        start = address(caller)
                    text = read(start, obj.functions[caller].size)
                    positions = slot.decoded_calls(isa, text, start, leaf)
                    ac.require(len(positions) == 1, f"{path}: wrong {caller} sites {positions}")
                    for off in sorted(positions):
                        before, after = wrapper(isa, preset, caller)
                        site = start + off
                        resume = site + slot.CALL_BYTES[isa]
                        dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                        ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                                   f"{path}: wrong transfer to {name}")
                        ac.require(off >= len(before) and text[off-len(before):off] == before and
                                   (not after or read(resume, len(after)) == after), f"{path}: wrong {caller} setup or reload")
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
                    stem = "parent-room"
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
