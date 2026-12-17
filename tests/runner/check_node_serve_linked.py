#!/usr/bin/env python3
"""Bind the stream cursor search and the guarded SERVE enqueue loop."""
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


ROOT = "lantern_node_serve"
CALLERS = ("lantern_node_step",)


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    branches = [(8, 24, 0x0062e063), (48, 60, 0x00031063), (72, 4, 0x00029063)]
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


# The row has 88 header bytes and must hold at least one ID. Check the
# stride-derived bound, the suffix update, the list length before loading
# the ID and the transition to SERVING after the work record is queued.
HANDOFF = {
    "x86_64": (
        "488b83a8000000 4889842420010000 4883e860 0f8207010000 48c1e803 4889842410010000 "
        "488bbb88000000 4801df 488b8390000000 4889842418010000 4883bc241801000000 0f84d3000000 "
        "4889bc2430010000 4883c720 488db42410010000 488d942428010000",
        "4885c0 0f85a2000000 488b842428010000 4883f8ff 0f8497000000 4829842418010000 "
        "48ff8c2418010000 480faf842420010000 4801842430010000 bf48000000",
        "4885c0 7460 488b842430010000 bf06000000 31f6 31d2 4c8b4850 49c1e903 488b4828 4c39c9 7329 "
        "488b4cc858 4c8b00 4c8b4810 49c1e108 4c034818",
        "488bbc2430010000 48c7472004000000 488bbc2430010000 4803bc2420010000 e925ffffff "
        "b801000000 eb02 31c0 4889842490000000"),
    "arm64": (
        "695640f9 e9a300f9 298101f1 83060054 29fd43d3 e99b00f9 69aa48a9 6002098b ea9f00f9 "
        "ea9f40f9 aa0500b4 e0ab00f9 00800091 e1c30491 e2230591",
        "a00400b5 e9a740f9 3f0500b1 80040054 ea9f40f9 4a0109cb 4a0500d1 ea9f00f9 eaab40f9 "
        "eba340f9 2a290b9b eaab00f9 000980d2",
        "e00200b4 e9ab40f9 c00080d2 010080d2 020080d2 2a2940f9 2b1540f9 7f0d4aeb 62010054 "
        "2a0d0b8b 432d40f9 240140f9 2a0940f9 250d40f9 a5200a8b",
        "e0ab40f9 890080d2 091000f9 e0ab40f9 e9a340f9 0000098b d5ffff17 200080d2 02000014 000080d2 e06b00f9"),
    "riscv64": (
        "83b2840a 96f9 13030006 63e7620a b3826240 93d23200 96f1 83b28408 03b30409 33855400 "
        "9af5 2e73 63080308 2ae2 13050502 8c11 b019",
        "3de9 ee72 7d53 638a6206 2e73 33035340 7d13 9af5 1263 ce73 b3827202 1693 1ae2 13058004",
        "29c5 9262 1945 8145 0146 03b30205 13533300 83b38202 63f66302 8e03 9693 83b68305 03b70200 "
        "03b30201 2203 83b78201 9a97",
        "1265 9142 23305502 1265 ce72 1695 95bf 0545 11a0 0145 aaf8"),
}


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
                size = slot.CALL_BYTES[isa]
                room = address("lantern_node_room")
                work = address("lantern_node_work")
                for offset in positions:
                    site = start + offset
                    before, after, args, back = map(bytes.fromhex, HANDOFF[isa])
                    reserve = site + size + len(after)
                    write = reserve + size + len(args)
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == leaf and offset >= len(before) and write + size + len(back) <= start + len(text),
                               f"{path}: wrong transfer to {name}")
                    ac.require(read(site - len(before), len(before)) == before
                               and read(site + size, len(after)) == after
                               and read(reserve + size, len(args)) == args
                               and read(write + size, len(back)) == back, f"{path}: wrong stream scan")
                    dest_room, _, _ = signed_call(isa, read, reserve, int(isa == "x86_64"))
                    ac.require(dest_room == room, f"{path}: wrong room destination")
                    dest_work, _, _ = signed_call(isa, read, write, int(isa == "x86_64"))
                    ac.require(dest_work == work, f"{path}: wrong work destination")
                    sites.append(dict(caller=caller, entry=start, site=site, resume=site + size,
                                      room=room, room_site=reserve,
                                      work=work, work_site=write,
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
