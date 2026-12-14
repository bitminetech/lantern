#!/usr/bin/env python3
"""Bind root lookups and their callers in the common and per-fork objects."""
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


SEEN = "lantern_seen_find_block"
POW = "lantern_node_pow_block"
ADD = "lantern_seen_add_block"
KNOWN = "lantern_seen_known"
LOOKUP = "lantern_block_lookup"
IMPORT = "lantern_bellatrix_node_import"

# Owner part, copied root, count and stride, output pointer, then conversion
# of the result index to a nullable row pointer. The offsets are relative to
# post-prologue SP. LOOKUP and ADD have identical search frames.
SETUP = {
    ("arm64", KNOWN): (64,
        "09a842a90000098b0b0680d2e24300914a2c02a9401c00f9292840a9492800a9292841a9492801a9"
        "e10302aa42c00091",
        "e92b44a90b0680d23f0500b120290b9be003809a"),
    ("arm64", ADD): (96,
        "09a842a90000098b0b0680d2e2c300914a2c02a9401c00f9292840a9492800a9292841a9492801a9"
        "e10302aa42c00091",
        "e92b46a90b0680d23f0500b120290b9be003809a"),
    ("arm64", IMPORT): (384,
        "092846a90000098b0b0c80d2e24305914a2c02a9401c00f9292840a9492800a9292841a9492801a9"
        "e10302aa42c00091",
        "e92b58a90b0c80d23f0500b120290b9be003809a"),
    ("x86_64", KNOWN): (48,
        "488b4728488b4f304801c748897c243848894c242048c744242830000000488b0648890424488b46"
        "084889442408488b46104889442410488b46184889442418488d3424488d542430",
        "488b4424304883f8ff740b486bc0304803442438eb0231c0"),
    ("x86_64", ADD): (80,
        "488b4728488b4f304801c748897c245848894c244048c744244830000000488b064889442420488b"
        "46084889442428488b46104889442430488b46184889442438488d742420488d542450",
        "488b4424504883f8ff740b486bc0304803442458eb0231c0"),
    ("x86_64", IMPORT): (320,
        "488b4760488b4f684801c74889bc244801000048898c243001000048c78424380100006000000048"
        "8b064889842410010000488b46084889842418010000488b46104889842420010000488b46184889"
        "842428010000488db42410010000488d942440010000",
        "488b8424400100004883f8ff740e486bc0604803842448010000eb0231c0"),
    ("riscv64", KNOWN): (48,
        "83328502033305031695930300030a86233066022334760208fe83b2050003b38500233056002334"
        "660083b2050103b3850123385600233c6600b28513060603",
        "c2726273fd5301456388720093030003b382720233055300"),
    ("riscv64", ADD): (80,
        "83328502033305031695930300031010233066022334760208fe83b2050003b38500233056002334"
        "660083b2050103b3850123385600233c6600b28513060603",
        "c6626663fd5301456388720093030003b382720233055300"),
    ("riscv64", IMPORT): (288,
        "83320506033385061695930300069019233066022334760208fe83b2050003b38500233056002334"
        "660083b2050103b3850123385600233c6600b28513060603",
        "92723273fd5301456388720093030006b382720233055300"),
}


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "bellatrix" if name == POW else None, name)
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


def wrapper(caller, isa):
    offset, before, after = SETUP[isa, ADD if caller == LOOKUP else caller]
    return offset, bytes.fromhex(before), bytes.fromhex(after)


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
            anchors = [f"lantern_{fork}_node_import" for fork in ac.FORKS]
            fork_bases = sorted(named(prefix + key) for key in anchors)
            for member in ("common", *ac.FORKS):
                common = member == "common"
                anchor = ADD if common else f"lantern_{member}_node_import"
                base = named(prefix + anchor)
                obj = get_object(directory, preset, "", member, os_name, isa)

                def address(name):
                    if name == anchor:
                        return base
                    if isa != "riscv64":
                        return base + obj.functions[name].offset - obj.functions[anchor].offset
                    if name == SEEN:
                        # Each relaxed local symbol precedes its caller. Also
                        # check all occurrences against the symbol table below.
                        caller = base if common else address(LOOKUP)
                        return max(q for q in syms[name] if q < caller)
                    if name == LOOKUP:
                        values = sorted(syms[name])
                        ac.require(len(values) == len(fork_bases), f"{path}: lookup multiplicity")
                        return values[fork_bases.index(base)]
                    return named(name)

                groups = {SEEN: (ADD, KNOWN) if common else (LOOKUP,)}
                if member == "bellatrix":
                    groups[POW] = (IMPORT,)
                for name, callers in groups.items():
                    leaf = address(name)
                    sites = []
                    for caller in callers:
                        start = address(caller)
                        text = read(start, obj.functions[caller].size)
                        out, before, after = wrapper(caller, isa)
                        positions = slot.decoded_calls(isa, text, start, leaf)
                        expected = 2 if caller == IMPORT else 1
                        ac.require(len(positions) == expected, f"{path}: wrong {caller} sites {positions}")
                        for off in positions:
                            site = start + off
                            resume = site + slot.CALL_BYTES[isa]
                            dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                            ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                                       f"{path}: wrong transfer to {name}")
                            ac.require(off >= len(before) and text[off-len(before):off] == before and
                                       read(resume, len(after)) == after, f"{path}: wrong {caller} setup")
                            sites.append(dict(caller=caller, entry=start, site=site, resume=resume,
                                              displacement=disp, operand=operand.hex(), output_offset=out))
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
        for name in (SEEN, POW):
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
