#!/usr/bin/env python3
"""Bind child search and the two import loops."""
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


ROOT = "lantern_node_children"
CALLERS = ("lantern_node_envelope_done", "lantern_node_event")


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    branches = [(8, 24, 0x0062e063), (100, 112, 0x00031063), (124, 4, 0x00029063)]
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


# Copy the parent root, stride 248 and WAITING status into the query.
# At each suffix reload count and base, checking status and the missing
# sentinel before passing the absolute index to try_import. The backward
# branch resumes with the cursor set to one beyond that index.
HANDOFF = {
    "x86_64": (
        "498b4500 4889442420 498b4508 4889442428 498b4510 4889442430 498b4518 4889442438 "
        "48c7442448f8000000 48c744245001000000 48c7042400000000 488b4b48 482b0c24 7648 "
        "48894c2440 48693c24f8000000 48037b40 488d7c3b20 488d742420 488d542458",
        "4885c0 751e 488b7c2458 4883ffff 7413 48033c24 488d4701 48890424", "ebae"),
    "arm64": (
        "c92a40a9 e92b06a9 c92a41a9 e92b07a9 091f80d2 2a0080d2 e9ab08a9 190080d2 692a44a9 "
        "4a0119eb 29020054 ea4300f9 6002098b 0b1f80d2 20030b9b 00800091 e1830191 e2630291",
        "000100b5 e04f40f9 1f0400b1 a0000054 0000198b 19040091", "eeffff17"),
    "riscv64": (
        "83320a00 16e0 83328a00 16e4 83320a01 16e8 83328a01 16ec 9302800f 16f4 8542 16f8 "
        "814b 83b28404 63f35b04 b3827241 16f0 83b20404 33855400 1303800f 33037303 1a95 "
        "13050502 8a85 3018",
        "09ed 6275 fd52 630a5500 5e95 930b1500", "65bf"),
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
                put = address("lantern_node_try_import")
                for offset in positions:
                    site = start + offset
                    before, after, back = map(bytes.fromhex, HANDOFF[isa])
                    write = site + size + len(after)
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == leaf and offset >= len(before) and write + size + len(back) <= start + len(text),
                               f"{path}: wrong transfer to {name}")
                    ac.require(read(site - len(before), len(before)) == before
                               and read(site + size, len(after)) == after
                               and read(write + size, len(back)) == back, f"{path}: wrong child scan")
                    dest_import, _, _ = signed_call(isa, read, write, int(isa == "x86_64"))
                    ac.require(dest_import == put, f"{path}: wrong import destination")
                    sites.append(dict(caller=caller, entry=start, site=site, resume=site + size,
                                      try_import=put, import_site=write,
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
