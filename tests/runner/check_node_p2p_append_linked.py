#!/usr/bin/env python3
"""Bind the P2P queue append and its pointer adapter."""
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


ROOT = "lantern_node_p2p_append"
CALLERS = ("lantern_node_step",)


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    branches = [(20, 112, 0x0072e063), (32, 100, 0x00628063),
                (48, 88, 0x000f9063), (96, 32, 0x63)]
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


def wrapper(isa):
    # Input prefix and combined inner length in adjacent words, then the queue.
    if isa == "x86_64":
        return (bytes.fromhex("4c89e7 4c89e8 4c29e0 48898424a0000000 488b442458 "
                              "48898424a8000000 488db424a0000000 488b542410"),
                bytes.fromhex("4885c00f85"), bytes.fromhex("488b4c242849890e"))
    if isa == "arm64":
        return (struct.pack("<6I", 0xaa1503e0, 0xcb1502c9, 0xf9404fea, 0xa90e2be9, 0x910383e1, 0xaa1b03e2),
                0xb5000000, struct.pack("<II", 0xf94037e9, 0xf90002e9))
    return (struct.pack("<HI5H", 0x854e, 0x413a02b3, 0x7362, 0xe116, 0xe51a, 0x010c, 0x8666),
            0x00051063, struct.pack("<HI", 0x62a2, 0x005ab023))


def failure_path(isa, read, resume, status):
    if isa == "x86_64":
        ac.require(read(resume, 5) == status, "missing test and failure branch")
        return resume + 9 + struct.unpack("<i", read(resume + 5, 4))[0]
    word, = struct.unpack("<I", read(resume, 4))
    if isa == "arm64":
        ac.require(word & 0xff00001f == status, "missing cbnz x0")
        return resume + (((word >> 5 & 0x7ffff) ^ 0x40000) - 0x40000) * 4
    ac.require(word & 0x01fff07f == status, "missing bnez a0")
    offset = (word >> 31 << 12 | (word >> 7 & 1) << 11 |
              (word >> 25 & 63) << 5 | (word >> 8 & 15) << 1)
    return resume + ((offset ^ 4096) - 4096)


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
                before, status, cleanup = wrapper(isa)
                for off in positions:
                    site = start + off
                    resume = site + slot.CALL_BYTES[isa]
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                               f"{path}: wrong transfer to {name}")
                    fail = failure_path(isa, read, resume, status)
                    ac.require(off >= len(before) and text[off-len(before):off] == before and
                               resume < fail < start + len(text) and read(fail, len(cleanup)) == cleanup, f"{path}: wrong {caller} setup or failure cleanup")
                    sites.append(dict(caller=caller, entry=start, failure=fail, site=site, resume=resume,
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
