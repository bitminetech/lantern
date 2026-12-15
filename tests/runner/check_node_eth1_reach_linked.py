#!/usr/bin/env python3
"""Bind the checked Eth1 follow reach to linked callers and both core profiles."""
import argparse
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

LEAF = "lantern_node_eth1_reach"
CALLS = {"lantern_node_eth1_next": (LEAF,), "lantern_node_eth1_block_add": (LEAF,)}


def image(target, preset, name):
    code, relocs = function_image(target, preset, None, name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    ac.require(relocs == [(28, ".local+0x2a", "R_RISCV_BRANCH")],
               f"{name}: unexpected local branch")
    ac.require(struct.unpack_from("<I", code, 28)[0] == 0x00039063, "expected BNE t2,zero,+0")
    # B-type imm[4:1] gets 7, branch from byte 28 to byte 42.
    code = code[:28] + struct.pack("<I", 0x00039763) + code[32:]
    ac.check_riscv_instruction_boundaries(code)
    return code


def wrapper(name, isa):
    """Frame, output slot, arguments, status branch, displacement and overflow epilogue."""
    first = name.endswith("_next")
    raw = bytes.fromhex
    if isa == "x86_64":
        frame = raw("535541544155415641574883ec" + ("68" if first else "78"))
        out = 32 if first else 48
        before = raw("488dbb20070000488d7424") + bytes([out])
        after = raw("4885c07533488b442420" if first else "4885c0753f")
        return frame, out, before, after, (56 if first else 68), raw("31c04883c468" if first else "4883c478")
    if isa == "arm64":
        frame = raw("fd7bb6a9fd030091")
        before = raw("60821c91e1830191")
        after = raw("400200b5e03340f9" if first else "200200b5f63340f9")
        return frame, 96, before, after, (72 if first else 68), raw("000080d2fb7345a9" if first else "fb7345a9")
    frame = raw("357186e0" if first else "717186e8")
    before = raw("13850472" + ("8a85" if first else "0c08"))
    after = raw("05ed0265" if first else "29e9")
    return frame, (0 if first else 16), before, after, (56 if first else 82), raw("01458660" if first else "c660")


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
            verified = {name: [] for name in leaves}
            for caller, expected in CALLS.items():
                symbol = obj.functions[caller]
                start = entry(caller)
                frame, out, before, after, delta, failure = wrapper(caller, isa)
                text = read(start, symbol.size)
                ac.require(text.startswith(frame), f"{path}: {caller} frame changed")
                sites = slot.locate(text, before, 1)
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
                               f"{path}: {caller} wrong destination or overflow check")
                    ac.require(isa != "riscv64" or (site + disp) % 2 == 0, "odd JALR address")
                    ac.require(read(resume + delta, len(failure)) == failure,
                               f"{path}: overflow bypasses the expected exit")
                    verified[name].append(dict(caller=caller, entry=start, site=site, resume=resume,
                                               displacement=disp, operand=operand.hex(), output_offset=out))
            profile = "lx" if prefix or accelerated else "scalar"
            for name, leaf in leaves.items():
                body = image(target, preset, name)
                ac.require(read(leaf, len(body)) == body, f"{path}: {prefix}{name} bytes differ")
                bias = 0
                if isa == "riscv64":
                    bias = 0 if leaf >= 0x80000000 else 0x80000000
                    ac.require(leaf % 4 == 0 and 0x80000000 <= leaf + bias <= 0x100000000 - 44,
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
