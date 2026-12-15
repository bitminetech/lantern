#!/usr/bin/env python3
"""Bind both IPv4 parsers, their three callers and their status checks."""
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


ROOT = "lantern_app_ipv4"
NUMBER = "lantern_app_dotted"
OPTIONS = "lantern_app_options"
CALLERS = ("lantern_app_engine_conf", "lantern_app_builder_conf")


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common" if name == ROOT else None, name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    branches = [(20, 88, 0x00058063),
                (32, 88, 0x01ee8063),
                (44, 158, 0x01eef063),
                (52, 158, 0x01ee7063),
                (84, 20, 0x00000063),
                (88, 158, 0x000e0063),
                (96, 158, 0x01e3f063),
                (112, 140, 0x00058063),
                (120, 158, 0x01e37063),
                (136, 12, 0x00000063),
                (144, 158, 0x01e31063)]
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


def adapter(isa, before, after):
    # Each adapter bounds the length, copies exactly that many bytes into
    # the frame, passes all three pointers, and reloads only on status zero.
    if isa == "x86_64":
        copy = bytes.fromhex("4c8d44242031c94839f1730e0fb6040f418804084883c101ebed"
                             "4c89c74889742438488d742438488d542430")
        n = 6 if before[-len(copy)-6:-len(copy)-4] == bytes.fromhex("0f87") else 2
        head = bytes.fromhex("4829fe4883fe0f")
        limit = before[:-len(copy)]
        checked = limit[:-n].endswith(head) and (n == 6 or limit[-2] == 0x77)
        size = 9 if after[3:5] == bytes.fromhex("0f85") else 5
        valid = after[:3] == bytes.fromhex("4885c0") and (size == 9 or after[3] == 0x75)
        reload = bytes.fromhex("488b542430")
    elif isa == "arm64":
        copy = bytes.fromhex("e98301910a0080d25f0101eba20000540b686a382b692a38"
                             "4a050091fbffff17e00309aae13f00f9e1e30191e2c30191")
        limit = before[:-len(copy)]
        checked = (limit[:-4].endswith(bytes.fromhex("210000cb3f3c00f1")) and
                   struct.unpack_from("<I", limit, len(limit)-4)[0] & 0xff00001f == 0x54000008)
        size = 4
        valid = struct.unpack_from("<I", after)[0] & 0xff00001f == 0xb5000000
        reload = bytes.fromhex("e13b40f9")
    else:
        copy = bytes.fromhex("8a820143637cb300b303650083c30300338e620023007e00"
                             "0503edb716852eec2c081008")
        limit = before[:-len(copy)]
        checked = (limit[:-4].endswith(bytes.fromhex("898dbd42")) and
                   struct.unpack_from("<I", limit, len(limit)-4)[0] & 0x01fff07f == 0xb2e063)
        word = struct.unpack_from("<I", after)[0]
        size = 4 if word & 3 == 3 else 2
        valid = (word & 0x01fff07f == 0x51063 if size == 4 else word & 0xe383 == 0xe101)
        reload = bytes.fromhex("c265")
    ac.require(checked and before.endswith(copy), "wrong bounded copy or arguments")
    ac.require(valid and after[size:size+len(reload)] == reload, "wrong status test or output reload")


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
            for name in ((ROOT, NUMBER) if app else (ROOT,)):
                member = "common" if name == ROOT else "app"
                obj = get_object(directory, preset, prefix, member, os_name, isa)
                anchor = OPTIONS if name == ROOT else "lantern_app_main"

                def address(symbol):
                    if isa == "riscv64":
                        return named(symbol)
                    return named(prefix + anchor) + obj.functions[symbol].offset - obj.text_labels[prefix + anchor]

                leaf = address(name)
                sites = []
                for caller in ((OPTIONS,) if name == ROOT else CALLERS):
                    start = named(prefix + OPTIONS) if caller == OPTIONS else address(caller)
                    extent = get_object(directory, preset, "", member, os_name, isa).functions[caller].size
                    text = read(start, extent)
                    positions = slot.decoded_calls(isa, text, start, leaf)
                    ac.require(len(positions) == 1, f"{path}: wrong {caller} sites {positions}")
                    off = positions[0]
                    site = start + off
                    resume = site + slot.CALL_BYTES[isa]
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == leaf, f"{path}: wrong transfer to {name}")
                    adapter(isa, text[:off], text[resume-start:])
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
                ac.require(body == image(target, preset, ROOT), f"{path}: parsers differ")
        for name in ((ROOT, NUMBER) if app else (ROOT,)):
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
