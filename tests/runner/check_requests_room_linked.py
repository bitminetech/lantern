#!/usr/bin/env python3
"""Bind the Electra and Fulu request checks and their query adapters."""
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


CALLERS = {"lantern_requests_room": ("lantern_block_room",)}


@cache
def image(target, preset, member, name):
    code, relocs = function_image(target, preset, member, name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


def wrapper(isa, preset, member):
    # Compare the full query construction, including the distinct Fulu zero.
    pending, votes, requests = ((0x29c2b8, 0x80110, 0x1f0) if preset == "mainnet"
                                else (0x28b8, 0x1110, 0x1b8))
    fields = [(0, pending + k) for k in range(0, 48, 8)]
    fields += [(0, 0), (0, votes), (0, votes + 8), (0, votes + 24)]
    fields += [(2, i) for i in (16, 32, 48)]
    base = {"x86_64": 32, "arm64": 96, "riscv64": 0}[isa]
    zero = member == "fulu"
    if isa == "x86_64":
        code = bytearray.fromhex("4531d2" if zero else "4889df 4889ee")
        code += bytes.fromhex("4c89942488000000 4c8b86") + struct.pack("<I", requests) + bytes.fromhex("4901f0")
    elif isa == "arm64":
        code = bytearray.fromhex("060080d2" if zero else "e00313aa e10314aa")
        code += struct.pack("<III", 0xf90067e6, 0xf9400022 | requests << 7, 0x8b020022)
    else:
        code = bytearray.fromhex("814e" if zero else "2685 ca85")
        code += struct.pack("<HIH", 0xf4f6, 0x5b603 | requests << 20, 0x962e)
    for i, (arg, offset) in enumerate(fields):
        pos = base + 8*i
        if isa == "x86_64":
            code += (bytes.fromhex("498b40") + bytes([offset]) if arg else
                     bytes.fromhex("488b87") + struct.pack("<I", offset) if offset else bytes.fromhex("488b07"))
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
            if arg or not offset:
                code += struct.pack("<I", (0x63283 if arg else 0x53283) | offset << 20)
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
        return code + bytes.fromhex("488d7c24") + bytes([base]), b""
    if isa == "arm64":
        return code + struct.pack("<I", 0x910003e0 | base << 10), b""
    return code + bytes.fromhex("0a85"), b""


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    os_name, isa = target.split("-")
    reports = []
    get_object = cache(archive_object)
    for path, preset, accelerated in profiles(directory, target):
        app = path.name.startswith("lantern-")
        forks = ("electra", "fulu") if app or all_binaries else ()
        if not forks:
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
        for member in forks:
            for prefix in (("", "lx_") if app and isa != "riscv64" else ("",)):
                profile = "lx" if prefix or accelerated else "scalar"
                obj = get_object(directory, preset, "", member, os_name, isa)
                anchor = f"lantern_{member}_node_import"

                def address(symbol):
                    if isa == "riscv64":
                        end = named(f"lantern_{member}_process_block")
                        return max(p for p in syms[symbol] if p < end)
                    return named(prefix + anchor) + obj.functions[symbol].offset - obj.functions[anchor].offset

                for name in CALLERS:
                    leaf = address(name)
                    sites = []
                    for caller in CALLERS[name]:
                        start = address(caller)
                        text = read(start, obj.functions[caller].size)
                        positions = slot.decoded_calls(isa, text, start, leaf)
                        ac.require(len(positions) == 1, f"{path}: wrong {caller} sites {positions}")
                        for off in sorted(positions):
                            before, after = wrapper(isa, preset, member)
                            site = start + off
                            resume = site + slot.CALL_BYTES[isa]
                            dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                            ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                                       f"{path}: wrong transfer to {name}")
                            ac.require(off >= len(before) and text[off-len(before):off] == before and
                                       (not after or read(resume, len(after)) == after), f"{path}: wrong {caller} setup or reload")
                            sites.append(dict(caller=caller, entry=start, site=site, resume=resume,
                                              displacement=disp, operand=operand.hex()))
                    body = image(target, preset, member, name)
                    ac.require(body == image(target, preset, "electra", name), f"{path}: different fork body")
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
                        stem = "requests-room"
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
