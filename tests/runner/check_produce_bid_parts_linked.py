#!/usr/bin/env python3
"""Bind the five BuilderBid layouts, offset normalization and result address conversion."""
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


FORKS = ("bellatrix", "capella", "deneb", "electra", "fulu")
CALLERS = {"lantern_produce_bid_parts": ("lantern_node_produce_block",)}


@cache
def image(target, preset, member, name):
    code, relocs = function_image(target, preset, member, name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


def wrapper(isa, preset, member):
    # The checked outer ByteList is at params + 40. The adapter saves its
    # base and expands four SSZ offsets, padding absent parts at message end.
    blobs = member not in ("bellatrix", "capella")
    requests = member in ("electra", "fulu")
    if isa == "x86_64":
        setup = ("498b442428 4889842490000000 488b4808 4801c1 48898c2400010000 "
                 "488b5010 48899424f8000000 8b01 48898424d8000000 4801c1 4829c2 "
                 "8b01 48898424e0000000")
        setup += "8b4104 48898424e8000000" if blobs else "48899424e8000000"
        setup += "8b4108 48898424f0000000" if requests else "48899424f0000000"
        setup += "488dbc24d8000000 488db42498000000"
        reload = ("488b8c2400010000 48018c2498000000 48018c24a0000000 "
                  "48018c24b0000000 48018c24c0000000 488d7c2420")
    elif isa == "arm64":
        setup = ("a91640f9 e96b00f9 2a0540f9 2a010a8b eaa300f9 2b0940f9 eb9f00f9 "
                 "4c0140b9 ec8f00f9 4a010c8b 6b010ccb 4c0140b9 ec9300f9")
        setup += "4c0540b9 ec9700f9" if blobs else "eb9700f9"
        setup += "4c0940b9 ec9b00f9" if requests else "eb9b00f9"
        setup += "e0630491 e1630391"
        reload = ("eaa340f9 e96f40f9 29010a8b e96f00f9 e97340f9 29010a8b e97300f9 "
                  "e97b40f9 29010a8b e97b00f9 e98340f9 29010a8b e98300f9 e0830191")
    else:
        # LWB reconstructs each possibly unaligned uint32 with four loads.
        def word(off):
            b = struct.pack("<I", 0x34e03 | off << 20)
            for i, shift in enumerate((0x0ea2, 0x0ec2, 0x0ee2), 1):
                b += struct.pack("<IHI", 0x34e83 | (off+i) << 20, shift, 0x01de6e33)
            return b.hex()
        setup = "83b28902 96f8 03b38200 1693 9af1 83b30201 9eed"
        setup += word(0) + "72fd 7293 b383c341" + word(0) + "f2e1"
        setup += word(4) + "f2e5" if blobs else "9ee5"
        setup += word(8) + "f2e9" if requests else "9ee9"
        setup += "2819 ac18"
        reload = "0e73 e672 9a92 96fc 8a62 9a92 16e1 ca62 9a92 16e9 8a72 9a92 16f1 0a85"
    return bytes.fromhex(setup), bytes.fromhex(reload)


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    os_name, isa = target.split("-")
    reports = []
    get_object = cache(archive_object)
    for path, preset, accelerated in profiles(directory, target):
        app = path.name.startswith("lantern-")
        forks = FORKS if app or all_binaries else ()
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
                        if symbol != "lantern_produce_bid_parts":
                            return named(f"lantern_{member}_" + symbol.removeprefix("lantern_"))
                        suffix = "node_produce_block"
                        end = named(f"lantern_{member}_{suffix}")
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
                        stem = "produce-bid-parts"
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
