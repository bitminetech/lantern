#!/usr/bin/env python3
"""Bind sync gap search, suffix advancement, hashing veto and cursor update."""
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


ROOT = "lantern_node_sync_gap"
CALLERS = ("lantern_node_sync",)


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    branches = [(8, 24, 0x0062e063), (52, 64, 0x00031063), (76, 4, 0x00029063)]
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


# From the syncing flag guard through the maximum of the next head slot and
# the sync cursor. Resolve both intervening calls to the block lookup.
HANDOFF = {
    "x86_64": (
        "48f74370080000000f85eb0400004c8b6b484c8b63404901dc488b83f80000004889442420"
        "48c7442430f800000048c7442408000000004d85ed74794c896c2428498d7c2440488d742420488d542438",
        "4885c00f859b040000488b4424384883f8ff744c4929c54869c8f80000004901cc49837c245805742e"
        "498d7c24204981c4f800000049ffcd",
        "4883f8ff759f48c74424080100000048c744242000000000eb8b48c744240800000000488d7b18",
        "4883f8ff0f8431040000488b42404883c0010f822304000048837c2408007407488983f8000000"
        "488b8bf80000004839c1480f47c14889442408"),
    "arm64": (
        "693a40f9c91b1837752240f9762640f97502158b697e40f9e93300f9091f80d2e93b00f9"
        "1b0080d2560300b4f63700f9a0020191e1830191e2e30191",
        "e01900b5e93f40f93f0500b120020054d60209cb0a1f80d235550a9ba92e40f93f1500f140010054"
        "a0820091b5e20391d60600d1",
        "1f0400b161fdff543b0080d2ff3300f9e8ffff171b0080d260620091",
        "1f0400b100170054292040f9290500b1a21600545b0000b4697e00f9fb0309aa697e40f93f011beb3b819b9a"),
    "riscv64": (
        "83b2040793f28200639c022c03ba840483b90404a69983b2840f16e09302800f16e8014c"
        "630d0a0452e4138509048a853008",
        "6313052ae2627d53638e6202330a5a401303800fb3826202969983b28905154363816202"
        "138509029389890f7d1a",
        "fd52e31955fa054c02e06db7014c13858401",
        "fd52630a552483b2050485026385022463040c0023bc540e168c83b2840f63735c00168c"),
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
                lookup = address("lantern_node_find_block")
                for offset in positions:
                    site = start + offset
                    before, after, back, final = map(bytes.fromhex, HANDOFF[isa])
                    parent = site + size + len(after)
                    head = parent + size + len(back)
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == leaf and offset >= len(before) and head + size + len(final) <= start + len(text),
                               f"{path}: wrong transfer to {name}")
                    ac.require(read(site - len(before), len(before)) == before
                               and read(site + size, len(after)) == after
                               and read(parent + size, len(back)) == back
                               and read(head + size, len(final)) == final, f"{path}: wrong gap scan")
                    for call in (parent, head):
                        target_fn, _, _ = signed_call(isa, read, call, int(isa == "x86_64"))
                        ac.require(target_fn == lookup, f"{path}: wrong block lookup")
                    sites.append(dict(caller=caller, entry=start, site=site, resume=site + size,
                                      find_block=lookup, parent_site=parent, head_site=head,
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
