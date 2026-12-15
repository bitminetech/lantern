#!/usr/bin/env python3
"""Bind the execution hash leaf and every block-slot fork lookup and output argument."""
import argparse
from functools import cache
import hashlib
import json
import struct
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
import check_node_store_slot_linked as slot
from check_get_seed_linked import function_image, profiles, signed_call
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses


LEAF = "lantern_node_el_hash"
CALLS = {"lantern_node_run": (LEAF,) * 7}
OUTPUTS = (0, 1, 2, 0, 1, 2, 0)
# Locals base, output pointer setup, bytes up to and following the intervening fork call.
SETUP = {
    "x86_64": (32, ("488d942480000000", "488d9424a0000000", "488d9424c0000000"),
               "4889bc2400010000 4889b42408010000 4889942410010000 488b7f40 488db3d8020000 "
               "4889bc2430010000 488dbc2430010000 488d942438010000",
               "4885c0 740c 48c784243801000000000000 488b842438010000 488bbc2430010000 "
               "488bbc2400010000 4889842400010000 488db42400010000 488b942410010000"),
    "arm64": (96, ("e2030391", "e2830391", "e2030491"),
              "e00714a9 002040f9 61620b91 e0bb00f9 e2c300f9 e0c30591 e2e30591",
              "400000b4 ffbf00f9 e0bf40f9 e2c340f9 e9a340f9 e0a300f9 e00309aa e1030591"),
    "riscv64": (0, ("9010", "1001", "1011"),
                "aae9 aeed 2861 9385842d 2ae2 32ea 0802 3002",
                "11c1 02e6 3265 5266 ce62 aae9 1685 8c09"),
}


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, None, name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    branches = [(20, 28, 0x00029063)]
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


def check_setup(isa, read, site, fork, index):
    local, outputs, before, after = SETUP[isa]
    column = OUTPUTS[index]
    prefix = bytes.fromhex(outputs[column] + before)
    suffix = bytes.fromhex(after)
    call = site - len(suffix) - slot.CALL_BYTES[isa]
    ac.require(read(call - len(prefix), len(prefix)) == prefix and
               read(call + slot.CALL_BYTES[isa], len(suffix)) == suffix,
               f"{isa}: incorrect node / query / output setup at {site:#x}")
    dest, _, _ = signed_call(isa, read, call, int(isa == "x86_64"))
    ac.require(dest == fork, f"{isa}: wrong fork destination at {call:#x}")
    return local + 96 + 32 * column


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
            obj = get_object(directory, preset, prefix, "common", os_name, isa)
            anchor = prefix + slot.ANCHOR
            base = named(anchor) - obj.text_labels[anchor]

            def entry(name):
                if isa == "riscv64":
                    return named(name)
                return base + obj.functions[name].offset

            leaves = {name: entry(name) for name in (LEAF,)}
            verified = {name: [] for name in leaves}
            for caller, expected in CALLS.items():
                label = prefix + caller if prefix + caller in obj.text_labels else caller
                scalar = get_object(directory, preset, "", "common", os_name, isa)
                symbol = obj.functions[label] if label in obj.functions else scalar.functions[caller]
                start = named(caller) if isa == "riscv64" else base + obj.text_labels[label]
                if label in syms:
                    ac.require(start in syms[label], f"{path}: wrong {label} address")
                text = read(start, symbol.size)
                sites = []
                for name, leaf in leaves.items():
                    actual = slot.decoded_calls(isa, text, start, leaf)
                    sites.extend((off, name) for off in actual)
                sites.sort()
                ac.require(tuple(fn for _, fn in sites) == expected, f"{path}: {caller} sites {sites}")
                for index, (off, name) in enumerate(sites):
                    out = check_setup(isa, read, start + off, entry("lantern_node_fork"), index)
                    site = start + off
                    resume = site + slot.CALL_BYTES[isa]
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == leaves[name],
                               f"{path}: {caller} wrong destination")
                    ac.require(isa != "riscv64" or (site + disp) % 2 == 0, "odd JALR address")
                    verified[name].append(dict(caller=caller, entry=start, site=site, resume=resume,
                                               displacement=disp, operand=operand.hex(), output_offset=out))
            profile = "lx" if prefix or accelerated else "scalar"
            for name, leaf in leaves.items():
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
                entries.append(dict(name=name, profile=profile, address=leaf, bias=bias, calls=verified[name],
                                    body_sha256=hashlib.sha256(body).hexdigest()))
        for name in (LEAF,):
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
