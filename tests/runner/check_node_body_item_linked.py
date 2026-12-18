#!/usr/bin/env python3
"""Bind the SSZ block item and its three status-guarded caller sites."""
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


ROOT = "lantern_node_body_item"
CALLERS = ("lantern_node_run", "lantern_node_run_vote")


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    branches = [
        (12, 452, 0x0072e063),
        (24, 452, 0x0072e063),
        (36, 452, 0x01c2e063),
        (88, 452, 0x0072e063),
        (104, 452, 0x01c2e063),
        (200, 452, 0x01e3e063),
        (204, 452, 0x0072e063),
        (216, 420, 0x00028063),
        (224, 452, 0x0072e063),
        (272, 452, 0x0072e063),
        (280, 452, 0x000f0063),
        (288, 452, 0x007ee063),
        (296, 424, 0x01eef063),
        (356, 400, 0x01eef063),
        (400, 452, 0x0076e063),
        (404, 452, 0x00d2e063),
        (416, 432, 0x00000063),
    ]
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


# The two count requests, then the indexed read with its guarded offset and length loads.
SITES = {
    "x86_64": (
        ("48c74424300400000048c7442438ffffffff4c89f7488d742430488d542440", "4885c07505488b4424404889442428"),
        ("48c74424300000000048c7442438ffffffff4c89f7488d742430488d542440", "4885c07505488b4424404889442420488d7c2420488b742408488d7658"),
        ("31f64883ff10400f94c648c1e6024889742420498b54244048895424284c89f7488d742420488d542430",
         "4885c00f85ca020000488b542438488b4c24404c01f24885c90f84b4020000"),
    ),
    "arm64": (
        ("890080d20a008092e92b07a9e00317aae1c30191e2030291", "400000b5e04340f9e03700f9"),
        ("090080d20a008092e92b07a9e00317aae1c30191e2030291", "400000b5e04340f9e03300f9e083019121630191"),
        ("5f4300f1e9179f9a29f57ed3aa2240f9e92b06a9e00317aae1830191e2c30191",
         "201400b5e18b47a9e102018bc21300b4"),
    ),
    "riscv64": (
        ("91427d5316e81aec56850c081010", "11e102752ae4"),
        ("81427d5316e81aec56850c081010", "11e102752ae00a8593858b05"),
        ("c142b3025c4093b212008a0216e003b309041ae456858a851008",
         "63170522e2650276d69563020622"),
    ),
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
                ac.require(len(positions) == (2 if caller == CALLERS[0] else 1), f"{path}: wrong {caller} sites {positions}")
                for n, off in enumerate(sorted(positions)):
                    which = n if caller == CALLERS[0] else 2
                    before, after = map(bytes.fromhex, SITES[isa][which])
                    site = start + off
                    resume = site + slot.CALL_BYTES[isa]
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                               f"{path}: wrong transfer to {name}")
                    ac.require(off >= len(before) and text[off-len(before):off] == before and
                               text[resume-start:resume-start+len(after)] == after,
                               f"{path}: wrong {caller} setup or reload")
                    sites.append(dict(caller=caller, entry=start, site=site, resume=resume,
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
