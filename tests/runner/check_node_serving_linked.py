#!/usr/bin/env python3
"""Bind the pending stream search to linked callers and both core profiles."""
import argparse
import hashlib
import json
from pathlib import Path
import sys
import struct

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_sha256_at_linked import patch_local
import check_node_store_slot_linked as slot
from check_get_seed_linked import function_image, profiles, signed_call
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses

LEAF = "lantern_node_serving"
ENTRY = "lantern_node_entry_serving"
CALLS = {"lantern_node_entry_serving": (LEAF, LEAF),
         "lantern_node_prune": (LEAF,), "lantern_node_db_sidecars": (LEAF,),
         "lantern_node_archive": (LEAF,)}
BRANCHES = [(8, 92), (16, 92), (32, 76), (48, 76), (64, 104), (72, 48), (88, 12)]


def image(target, preset, name):
    code, relocs = function_image(target, preset, None, name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    ac.require(relocs == [(off, f".local+{to:#x}", "R_RISCV_BRANCH") for off, to in BRANCHES],
               f"{name}: unexpected local branches")
    code = bytearray(code)
    for off, to in BRANCHES:
        patch_local(code, off, "R_RISCV_BRANCH", to)
    ac.check_riscv_instruction_boundaries(code)
    return bytes(code)


def wrapper(isa, caller):
    """Each caller supplies the address of the ID, resolved table, layout and separate stack slot."""
    i = list(CALLS).index(caller)
    raw = bytes.fromhex
    if isa == "x86_64":
        frame = ("4883ec18", "535541544155415641574883ec38",
                 "535541544155415641574881eca8000000", "535541544155415641574881ec88000000")[i]
        ids = (("488d5748", "488d97d8000000"), ("498d542430",), ("488d5030",), ("488d5030",))[i]
        setup = "488bbb880000004801df488db390000000488d4c24" + ("20" if i else "08")
        out = 32 if i else 8
        after = "488b442420" if i else "488b442408"
    elif isa == "arm64":
        frame = ("fd7bbea9", "fd7bb9a9", "fd7bb1a9", "fd7bb4a9")[i] + "fd030091"
        ids = (("02200191", "02600391"), ("42c30091",), ("82c10091",), ("02c00091",))[i]
        setup = "604640f96002008b61420291" + ("e3830191" if i else "e3630091")
        out = 96 if i else 24
        after = "e03340f9" if i else "e00f40f9"
    else:
        frame = ("011106e8", "597106e8", "517106e9", "317186f0")[i]
        ids = (("13068504", "1306850d"), ("13060c03",), ("13860203",), ("13060503",))[i]
        setup = "c864269593850409" + ("8a86" if i else "3400")
        out = 0 if i else 8
        after = "0265" if i else "2265"
    return raw(frame), out, [raw(source + setup) for source in ids], raw(after)


def check_entry(target, preset, isa, read, entry, lookup):
    raw, relocs = function_image(target, preset, None, ENTRY)
    code = bytearray(raw)
    offsets, kind = {"x86_64": ((28, 67), "rel32"), "arm64": ((28, 60), "call"),
                     "riscv64": ((16, 44), "R_RISCV_CALL_PLT")}[isa]
    expected = [(off, LEAF, kind) for off in offsets]
    if isa == "riscv64":
        expected.insert(1, (30, ".local+0x34", "R_RISCV_BRANCH"))
        patch_local(code, 30, "R_RISCV_BRANCH", 52)
    ac.require(relocs == expected, f"{ENTRY}: unexpected relocations {relocs}")
    ac.require(entry - lookup == (96 if isa == "x86_64" else 128),
               f"{ENTRY}: unexpected distance to stream search {entry - lookup}")
    calls = []
    for off in offsets:
        dest, disp, operand = signed_call(isa, read, entry, off)
        site = entry + off - int(isa == "x86_64")
        ac.require(dest == lookup, f"{ENTRY}: wrong search address")
        ac.require(isa != "riscv64" or (site + disp) % 2 == 0, "odd JALR address")
        code[off:off + len(operand)] = operand
        calls.append(dict(caller=ENTRY, entry=entry, site=site, resume=site + slot.CALL_BYTES[isa],
                          displacement=disp, operand=operand.hex(), output="forwarded"))
    if isa == "riscv64":
        ac.check_riscv_instruction_boundaries(code)
    ac.require(read(entry, len(code)) == code, f"{ENTRY}: linked bytes differ")
    ac.require(slot.decoded_calls(isa, code, entry, lookup) ==
               [off - int(isa == "x86_64") for off in offsets], f"{ENTRY}: extra call")
    return bytes(code), calls


def inbound(isa, caller, start, raw, addr):
    before, after, out = {
        "x86_64": (("4c89e7" if caller == "lantern_node_prune" else "488b7c2408") +
                   "4889fa488bbb880000004801df488db390000000488d4c2420", "488b4424204885c0", 32),
        "arm64": ("e0031aaae20300aa604640f96002008b61420291e3830191", "e03340f9", 96),
        "riscv64": ("62852a86c8642695938504098a86", "0265", 0)
    }[isa]
    sites = slot.locate(raw, bytes.fromhex(before), 1)
    ac.require(len(sites) == (3 if caller == "lantern_node_prune" else 1) and
               sites == slot.decoded_calls(isa, raw, start, addr),
               f"{caller}: changed entry-search calls or setup at {sites}")
    for off in sites:
        site = start + off
        resume = off + slot.CALL_BYTES[isa]
        dest, disp, operand = signed_call(isa, lambda p, n: raw[p-start:p-start+n], site, int(isa == "x86_64"))
        ac.require(dest == addr and raw[resume:].startswith(bytes.fromhex(after)),
                   f"{caller}: wrong destination or result reload")
        ac.require(isa != "riscv64" or (site + disp) % 2 == 0, "odd JALR address")
        yield dict(caller=caller, entry=start, site=site, resume=start + resume,
                   displacement=disp, operand=operand.hex(), output_offset=out)


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    os_name, isa = target.split("-")
    reports = []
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
            obj = archive_object(directory, preset, prefix, "common", os_name, isa)
            anchor = prefix + slot.ANCHOR
            base = named(anchor) - obj.text_labels[anchor]

            def entry(name):
                if isa == "riscv64":
                    return named(name)
                return base + obj.functions[name].offset

            leaves = {name: entry(name) for name in (LEAF,)}
            parent = entry(ENTRY)
            pair, outgoing = check_entry(target, preset, isa, read, parent, leaves[LEAF])
            verified = {LEAF: outgoing}
            incoming = []
            for caller, expected in CALLS.items():
                if caller == ENTRY:
                    continue
                symbol = obj.functions[caller]
                start = entry(caller)
                frame, out, setups, after = wrapper(isa, caller)
                text = read(start, symbol.size)
                ac.require(text.startswith(frame), f"{path}: {caller} frame changed")
                if caller in ("lantern_node_prune", "lantern_node_archive"):
                    incoming.extend(inbound(isa, caller, start, text, parent))
                sites = [off for setup in setups for off in slot.locate(text, setup, 1)]
                ac.require(len(sites) == len(expected), f"{path}: {caller} setups at {sites}, output {out}")
                for name, leaf in leaves.items():
                    actual = slot.decoded_calls(isa, text, start, leaf)
                    ac.require(actual == [s for s, fn in zip(sites, expected) if fn == name],
                               f"{path}: {caller} unexpected transfers to {name}")
                for off, name in zip(sites, expected):
                    site = start + off
                    resume = site + slot.CALL_BYTES[isa]
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == leaves[name] and read(resume, len(after)) == after,
                               f"{path}: {caller} wrong destination or output reload")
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
                if isa == "riscv64":
                    ac.require(parent + bias + len(pair) + 2 <= 0x100000000, "entry outside Sail RAM")
                elif isa == "x86_64":
                    ac.require(parent + len(pair) < 2**47, "noncanonical entry")
                if bodies and app:
                    gap = parent - leaf
                    mapped = struct.pack("<Q", gap) + body + bytes(gap - len(body)) + pair
                    (directory / f"node-entry-serving-{preset}-{profile}.bin").write_bytes(mapped)
                    stem = name.removeprefix("lantern_").replace("_", "-")
                    (directory / f"{stem}-{preset}-{profile}.bin").write_bytes(body)
                entries.append(dict(name=ENTRY, profile=profile, address=parent, bias=bias, calls=incoming,
                                    lookup=leaf, body_sha256=hashlib.sha256(pair).hexdigest()))
                entries.append(dict(name=name, profile=profile, address=leaf, bias=bias, calls=verified[name],
                                    body_sha256=hashlib.sha256(body).hexdigest()))
        for name in (LEAF, ENTRY):
            if name in syms:
                ac.require({x["address"] for x in entries if x["name"] == name} == (syms[name] | syms.get("lx_" + name, set())),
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
