#!/usr/bin/env python3
"""Bind the Gloas PTC window lookup and five caller workspaces and exclude both inlined lookups."""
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


CALLERS = {"lantern_ptc_at": (
    "lantern_get_ptc", "lantern_get_indexed_payload_attestation",
    "lantern_notify_ptc_messages", "lantern_on_payload_attestation_message",
    "lantern_node_ptc_duties", "lantern_node_ptc", "lantern_node_produce_fold",
)}


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "gloas", name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


def wrapper(isa, preset, caller):
    # Each caller saves state, reads slot and fork epoch at offsets 48 and 112,
    # then passes query and output 32 bytes apart. Check the address calculation
    # following the call as well as the three reloads.
    i = CALLERS["lantern_ptc_at"].index(caller)
    full = preset == "mainnet"
    shift = 5 if full else 3
    if isa == "x86_64":
        base = (48, 48, 96, 112, 240, 0, 128)[i]

        def stack(op, reg, d):
            n = base + d
            mod = 0 if n == 0 else 1 if n < 128 else 2
            return bytes((0x48, op, mod * 64 + reg * 8 + 4, 0x24)) + n.to_bytes((0, 1, 4)[mod], "little")

        setup = (stack(0x89, 7, 48) + bytes.fromhex("488b4730") + stack(0x89, 0, 0) +
                 stack(0x89, 6, 8) + bytes.fromhex("488b4270") + stack(0x89, 0, 16) +
                 stack(0xc7, 0, 24) + struct.pack("<I", shift) + stack(0x8d, 7, 0) + stack(0x8d, 6, 32))
        reloads = stack(0x8b, 7, 48) + stack(0x8b, 6, 32) + stack(0x8b, 0, 40)
        calc = bytes.fromhex("4869f600100000 488db43740d72900" if full else "4869f680000000 488db437482d0000")
    elif isa == "arm64":
        base = (112, 112, 160, 176, 304, 16, 192)[i]

        def store(r, d):
            return 0xf90003e0 | r | ((base + d) << 7)

        setup = struct.pack("<10I", store(0, 48), 0xf9401809, store(9, 0), store(1, 8),
                            0xf9403849, store(9, 16), 0xd2800009 | shift << 5, store(9, 24),
                            0x910003e0 | base << 10, 0x910003e1 | (base+32) << 10)
        reloads = struct.pack("<3I", *(store(r, off) | 0x400000 for r, off in ((9, 48), (10, 32), (0, 40))))
        calc = bytes.fromhex(("0b0082d2 10e89ad2 3005a0f2" if full else "0b1080d2 10a985d2") +
                             " 2101108b 41050b9b")
    else:
        # Compressed stack instructions vary with the caller's frame size.
        base = (16, 16, 64, 80, 192, 0, 96)[i]
        stores, loads = {
            16: ("aae08332050316e82eec8332060716f0 {} 16f408080c18", "866242736275"),
            64: ("aaf88332050396e0aee48332060796e8 {} 96ec88008c10", "c67206732675"),
            80: ("2ae18332050396e8aeec8332060796f0 {} 96f488088c18", "8a6246736675"),
            192: ("aaf98332050396e1aee58332060796e9 {} 96ed88018c11", "ce720e732e75"),
            0: ("2af88332050316e02ee48332060716e8 {} 16ec0a850c10", "c27202732275"),
            96: ("2ae98332050396f0aef48332060796f8 {} 96fc88100c01", "ca620a632a65"),
        }[base]
        setup = bytes.fromhex(stores.format("9542" if full else "8d42"))
        reloads = bytes.fromhex(loads)
        calc = bytes.fromhex("856333037302b7d8290093880874b38512019a95" if full else
                             "93030008330373028d68938888d4b38512019a95")
    return setup, reloads + calc


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    os_name, isa = target.split("-")
    reports = []
    get_object = cache(archive_object)
    for path, preset, accelerated in profiles(directory, target):
        app = path.name.startswith("lantern-")
        if not app and (not all_binaries or "-gloas" not in path.name):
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
            member = "gloas"
            obj = get_object(directory, preset, "", member, os_name, isa)
            anchor = "lantern_gloas_node_import"

            def address(symbol):
                if isa == "riscv64":
                    if symbol.startswith("lantern_node_"):
                        location = named(symbol.replace("lantern_node_", "lantern_gloas_node_"))
                        ac.require(location in syms[symbol], f"{path}: missing Gloas alias for {symbol}")
                        return location
                    return named(symbol)
                return named(prefix + anchor) + obj.functions[symbol].offset - obj.functions[anchor].offset

            for name in CALLERS:
                leaf = address(name)
                sites = []
                for caller in CALLERS[name]:
                    start = address(caller)
                    text = read(start, obj.functions[caller].size)
                    positions = slot.decoded_calls(isa, text, start, leaf)
                    if caller in ("lantern_get_ptc", "lantern_get_indexed_payload_attestation"):
                        ac.require(not positions, f"{path}: unexpected PTC call in inlined accessor")
                        continue
                    ac.require(len(positions) == 1, f"{path}: wrong {caller} sites {positions}")
                    for off in sorted(positions):
                        before, after = wrapper(isa, preset, caller)
                        site = start + off
                        resume = site + slot.CALL_BYTES[isa]
                        dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                        ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                                   f"{path}: wrong transfer to {name}")
                        ac.require(off >= len(before) and text[off-len(before):off] == before and
                                   read(resume, len(after)) == after, f"{path}: wrong {caller} setup or reload")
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
                    stem = "ptc-at"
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
