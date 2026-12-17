#!/usr/bin/env python3
"""Bind the completed-slot vote search and the gossip queue loop."""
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


ROOT = "lantern_node_vote_due"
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


# Check the current slot, guard the decrement and scan each remaining suffix.
# Require room before enqueue and mark the message only after submission.
HANDOFF = {
    "x86_64": (
        "4889ef 4889bc2418010000 4889b42420010000 4c89842428010000 4c898c2430010000 488d7f08 488db42410010000",
        "4885c0 740c 48c784241001000000000000 488b842410010000 488bbc2418010000 488bb42420010000 "
        "4c8b842428010000 4c8b8c2430010000 4885c0 0f84db000000 48ff8c2410010000 48c784242001000060000000 "
        "488bbbe0000000 4801df 488b83e8000000 4889842418010000 4883bc241801000000 0f849f000000 "
        "4889bc2430010000 4883c728 488db42410010000 488d942428010000",
        "4885c0 7572 488b842428010000 4883f8ff 746b 4829842418010000 48ff8c2418010000 486bc060 "
        "4801842430010000 bf48000000",
        "4885c0 7439 488b842430010000 bf12000000 31f6 31d2 488b4820 4c8b00 4531c9",
        "488bbc2430010000 48c7472807000000 4883c760 e959ffffff b801000000 eb02 31c0 4809842490000000"),
    "arm64": (
        "e00314aa e19f00f9 eba300f9 eca700f9 edab00f9 eeaf00f9 00200091 e1c30491",
        "400000b4 ff9b00f9 e09b40f9 e19f40f9 eba340f9 eca740f9 edab40f9 eeaf40f9 a00500b4 000400d1 "
        "e09b00f9 090c80d2 e9a300f9 692a4ea9 6002098b ea9f00f9 ea9f40f9 8a0400b4 e0ab00f9 00a00091 "
        "e1c30491 e2230591",
        "800300b5 e9a740f9 3f0500b1 60030054 ea9f40f9 4a0109cb 4a0500d1 ea9f00f9 eaab40f9 0b0c80d2 "
        "2a290b9b eaab00f9 000980d2",
        "c00100b4 e9ab40f9 400280d2 010080d2 020080d2 231140f9 240140f9 050080d2",
        "e0ab40f9 e90080d2 091400f9 00800191 deffff17 200080d2 02000014 000080d2 e96b40f9 290100aa e96b00f9"),
    "riscv64": (
        "4a85 aef5 f2f9 f6fd 7ae2 2105 8c11",
        "11c1 82f1 0e75 ae75 4e7e ee7e 126f 59c5 7d15 aaf1 93020006 96f9 83b2040e 03b3840e 33855400 "
        "9af5 2e73 63090306 2ae2 13058502 8c11 b019",
        "21ed ee72 7d53 638b6204 2e73 33035340 7d13 9af5 1263 93030006 b3827202 1693 1ae2 13058004",
        "0dc5 9262 4945 8145 0146 83b60202 03b70200 8147",
        "1265 9d42 23345502 13050506 49bf 0545 11a0 0145 c672 b3e2a200 96f8"),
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
                    prior, before, after, args, back = map(bytes.fromhex, HANDOFF[isa])
                    current = site - len(before) - size
                    ac.require(current - len(prior) >= start and read(current - len(prior), len(prior)) == prior,
                               f"{path}: wrong slot arguments")
                    clock, _, _ = signed_call(isa, read, current, int(isa == "x86_64"))
                    ac.require(clock == address("lantern_node_store_slot"), f"{path}: wrong slot callee")
                    reserve = site + size + len(after)
                    write = reserve + size + len(args)
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == leaf and offset >= len(before) and write + size + len(back) <= start + len(text),
                               f"{path}: wrong transfer to {name}")
                    ac.require(read(site - len(before), len(before)) == before
                               and read(site + size, len(after)) == after
                               and read(reserve + size, len(args)) == args
                               and read(write + size, len(back)) == back, f"{path}: wrong gossip vote scan")
                    dest_room, _, _ = signed_call(isa, read, reserve, int(isa == "x86_64"))
                    ac.require(dest_room == room, f"{path}: wrong room destination")
                    dest_work, _, _ = signed_call(isa, read, write, int(isa == "x86_64"))
                    ac.require(dest_work == work, f"{path}: wrong work destination")
                    sites.append(dict(caller=caller, entry=start, site=site, resume=site + size,
                                      store_slot=clock, slot_site=current, room=room, room_site=reserve,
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
