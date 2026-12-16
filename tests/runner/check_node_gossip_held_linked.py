#!/usr/bin/env python3
"""Bind Gloas state-gating queries and the sidecar, envelope and bid call sites."""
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


ROOT = "lantern_node_gossip_held"


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "gloas", name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    branches = [(8, 24, 0x0062e063), (84, 96, 0x00031063), (108, 4, 0x00029063)]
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


def wrapper(isa, i, preset):
    size = 576 if preset == "mainnet" else 328
    if isa == "x86_64":
        root = ("488d7d38488b7320", "488d7930488b7320", "488d792831f648837b18007404488b7310")
        before = bytes.fromhex(root[i] +
            "488d9424b0000000 f30f6f07 f30f6f4f10 f30f7f02 f30f7f4a10 488b7b08 488b8f10010000"
            "4803bf08010000 31c0 4885f6 480f45c8 48894a20 48c74228") + slot.u32(size) + bytes.fromhex("4889d6 488d5230")
        return 224, before, bytes.fromhex("4883bc24e0000000ff 740d 49c745002c000000")
    if isa == "arm64":
        root = ("691240f980e20091", "691240f940c30091", "20a10091690a40f96a0e40f95f0100f1e903899a")
        before = bytes.fromhex(root[i] +
            "e2c30391 104440a9 504400a9 104441a9 504401a9 600640f9 0aac50a9 00000a8b"
            "3f0100f1 6b019f9a") + slot.u32(0xd280000a | size << 5) + bytes.fromhex("4b2802a9 e10302aa 42c00091")
        return 288, before, bytes.fromhex("e99340f9 3f0500b1 80000054 890580d2 c90200f9")
    root = ("130589038c70", "13050c038c70", "13858202814583b28401638302008c68")
    before = bytes.fromhex(root[i] +
        "13060109 03380500 83388500 23300601 23341601 03380501 83388501 23380601 233c1601"
        "03b58400 83328510 03330511 33055500 93b21500 b3025040 33735300 23306602")
    before += slot.u32(0x293 | size << 20) + bytes.fromhex("23345602 93050600 13060603")
    return 192, before, bytes.fromhex("8332010c 1303f0ff 63886200 9302c002 23305a00")


def ok_exit(isa, read, pc):
    if isa == "x86_64":
        op, delta = struct.unpack("<Bi", read(pc, 5))
        ac.require(op == 0xe9, "missing IGNORE jump")
        return pc + 5 + delta, bytes.fromhex("31c0")
    word, = struct.unpack("<I", read(pc, 4))
    if isa == "arm64":
        ac.require(word >> 26 == 5, "missing IGNORE branch")
        return pc + (word & 0x3ffffff)*4, bytes.fromhex("000080d2")
    ac.require(word & 0xfff == 0x6f, "missing IGNORE jump")
    delta = ((word >> 21 & 1023) << 1 | (word >> 20 & 1) << 11 |
             (word & 0xff000) | (word >> 31) << 20)
    return pc + delta, bytes.fromhex("0145")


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
            member = "gloas"
            obj = get_object(directory, preset, "", member, os_name, isa)
            name = ROOT
            caller = "lantern_node_gossip"
            start = named(prefix + "lantern_gloas_node_gossip")
            if isa == "riscv64":
                leaf = named(name)
            else:
                leaf = start + obj.functions[name].offset - obj.functions[caller].offset
            sites = []
            exits = set()
            text = read(start, obj.functions[caller].size)
            positions = slot.decoded_calls(isa, text, start, leaf)
            ac.require(len(positions) == 3, f"{path}: wrong {caller} sites {positions}")
            for i, off in enumerate(positions):
                out, before, after = wrapper(isa, i, preset)
                site = start + off
                resume = site + slot.CALL_BYTES[isa]
                dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                           f"{path}: wrong transfer to {name}")
                ac.require(off >= len(before) and text[off-len(before):off] == before and
                           read(resume, len(after)) == after, f"{path}: wrong {caller} setup")
                end, zero = ok_exit(isa, read, resume + len(after))
                ac.require(resume < end < start + len(text) and read(end, len(zero)) == zero,
                           f"{path}: wrong IGNORE continuation")
                exits.add(end)
                sites.append(dict(caller=caller, entry=start, site=site, resume=resume,
                                  displacement=disp, operand=operand.hex(), output_offset=out))
            ac.require(len(exits) == 1, f"{path}: different success exits")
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
