#!/usr/bin/env python3
"""Bind the sampling mask, column, output and status paths."""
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


ROOT = "lantern_node_sampled"
CALLERS = ("lantern_node_event", "lantern_node_topics")


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


def wrapper(isa, k, pc, read):
    # The event passes NodeEvent.index or NodeBlob.index. The topic loop
    # spills its own column number next to the separate result word.
    if isa == "x86_64":
        setup = ("498d742478 488d542450", "498d7520 488d542450",
                 "4c896c2430 488d742430 488d542438")[k]
        before = bytes.fromhex("488dbbb8010000 " + setup)
        ac.require(read(pc, 3) == bytes.fromhex("4885c0"), "missing status test")

        def jump(p, cond):
            if read(p, 1) == bytes([0x70 + cond]):
                return p + 2, p + 2 + struct.unpack("b", read(p + 1, 1))[0]
            ac.require(read(p, 2) == bytes([15, 0x80 + cond]), "bad branch")
            return p + 6, p + 6 + struct.unpack("<i", read(p + 2, 4))[0]

        p, fail = jump(pc + 3, 5)
        ac.require(read(p, 6) == bytes.fromhex("48837c24") + bytes([56 if k == 2 else 80, 0]),
                   "wrong flag test")
        end, absent = jump(p + 6, 4)
    elif isa == "arm64":
        words = ((0x9101e2a1, 0x910243e2), (0x910082c1, 0x910243e2),
                 (0xf9003bf6, 0x9101c3e1, 0x9101e3e2))[k]
        before = struct.pack("<I", 0x9106e260) + b"".join(struct.pack("<I", w) for w in words)
        a, b, c = struct.unpack("<III", read(pc, 12))
        ac.require(a & 0xff00001f == 0xb5000000 and c & 0xff00001f == 0xb4000009 and
                   b == (0xf9403fe9 if k == 2 else 0xf9404be9), "wrong flag or status test")
        fail = pc + ((a >> 5) & 0x7ffff) * 4
        absent = pc + 8 + ((c >> 5) & 0x7ffff) * 4
        end = pc + 12
    else:
        setup = ("93858907 1018", "93050a02 1018", "52e8 0c08 3008")[k]
        before = bytes.fromhex("1385841b " + setup)
        a, b, c = struct.unpack("<HHI", read(pc, 8))
        ac.require(a & 0xe383 == 0xe101 and b == (0x62e2 if k == 2 else 0x72c2)
                   and c & 0x01fff07f == 0x00028063, "wrong flag or status test")
        fail = pc + (((a >> 12) & 1) << 8 | ((a >> 10) & 3) << 3 | ((a >> 5) & 3) << 6 |
                     ((a >> 3) & 3) << 1 | ((a >> 2) & 1) << 5)
        absent = pc + 4 + ((c >> 31) << 12 | ((c >> 7) & 1) << 11 |
                           ((c >> 25) & 63) << 5 | ((c >> 8) & 15) << 1)
        end = pc + 8
    ac.require(fail == absent and end < fail, "status and false must skip the same path")
    return before, fail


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
                ac.require(len(positions) == (2 if caller == "lantern_node_event" else 1),
                            f"{path}: wrong {caller} sites {positions}")
                for index, off in enumerate(sorted(positions)):
                    site = start + off
                    resume = site + slot.CALL_BYTES[isa]
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                               f"{path}: wrong transfer to {name}")
                    k = index if caller == "lantern_node_event" else 2
                    before, skip = wrapper(isa, k, resume, read)
                    ac.require(off >= len(before) and text[off-len(before):off] == before and
                               skip < start + len(text), f"{path}: wrong {caller} sampling setup")
                    sites.append(dict(caller=caller, entry=start, site=site, resume=resume, skip=skip,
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
