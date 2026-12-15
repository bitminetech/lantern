#!/usr/bin/env python3
"""Bind the node handle and stream list lookups and free response counts to linked callers and both core profiles."""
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

FREE = "lantern_node_free_responses"
LIST = "lantern_node_stream_list"
OPENING = "lantern_node_find_opening"
MESSAGE = "lantern_node_find_message"
STREAM = "lantern_node_find_stream"
PEER = "lantern_node_find_peer"
CALLS = {
    "lantern_node_lc_validated": (MESSAGE,),
    "lantern_node_lc_served": (STREAM,),
    "lantern_node_sidecar_ask": (FREE, FREE),
    "lantern_node_event": (MESSAGE, STREAM, MESSAGE),
    "lantern_node_notice": (OPENING, OPENING, PEER, STREAM, LIST, STREAM, STREAM),
    "lantern_node_message_status": (MESSAGE,),
    "lantern_node_peer_status": (PEER,),
    "lantern_node_response": (LIST, PEER),
}


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, None, name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    branches = [(8, 24, 0x0062e063), (32, 44, 0x00731063), (56, 4, 0x00029063)]
    if name == OPENING:
        branches = [(8, 24, 0x0062e063), (48, 60, 0x00031063), (72, 4, 0x00029063)]
    if name == LIST:
        branches = [(8, 32, 0x00028063)]
    if name == FREE:
        branches = [(12, 24, 0x0062e063), (28, 36, 0x00031063), (48, 8, 0x00029063)]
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


def wrapper(caller, isa, name):
    if name == OPENING:
        name = STREAM
    # Stack offsets of the query words in the lookup call frames.
    index = ("x86_64", "arm64", "riscv64").index(isa)
    if name == FREE:
        # Node_responses at 0x1738 is followed by Node_response_bytes.
        out = (128, 192, 96)[index]
        if isa == "x86_64":
            before = bytes.fromhex("488db338170000 488b3e 4801df") + slot.x86_stack(0x8d, 2, out)
            after = slot.x86_stack(0x8b, 0, out)
        elif isa == "arm64":
            before = bytes.fromhex("01e782d2 6102018b 200040f9 6002008b") + slot.u32(0x910003e2 | (out << 10))
            after = slot.arm_stack(0xf9400000, 0, out)
        else:
            before = bytes.fromhex("8565 93858573 a695 8861 2695") + slot.rv_stack_address(out, 12)
            after = slot.rv_load(10, out)
        return out, before, after
    pos = {"lantern_node_lc_validated": (32, 96, 0),
           "lantern_node_lc_served": (32, 96, 0),
           "lantern_node_sidecar_ask": (128, 192, 96),
           "lantern_node_event": (80, 144, 48),
           "lantern_node_notice": (128, 208, 96),
           "lantern_node_message_status": (16, 32, 16),
           "lantern_node_peer_status": (128, 192, 96),
           "lantern_node_response": (144, 176, 80)}[caller][index]
    if name == LIST:
        # The stream response word is in the existing stream. Three layout
        # words and the result reuse the lookup area in the caller frame.
        out = pos + 24
        if isa == "x86_64":
            enc = slot.x86_stack
            before = bytes.fromhex("4889f8 4829d8 4883c040") + enc(0x89, 0, pos)
            before += bytes.fromhex("488b8338170000 4883c008") + enc(0x89, 0, pos + 8)
            before += bytes.fromhex("488b8348170000") + enc(0x89, 0, pos + 16)
            before += bytes.fromhex("4883c730") + enc(0x8d, 6, pos) + enc(0x8d, 2, out)
            after = enc(0x8b, 0, out) + bytes.fromhex("4801d8")
        elif isa == "arm64":
            before = bytes.fromhex("090013cb 29010191") + slot.arm_stack(0xf9000000, 9, pos)
            before += bytes.fromhex("699e4bf9 29210091") + slot.arm_stack(0xf9000000, 9, pos + 8)
            before += bytes.fromhex("69a64bf9") + slot.arm_stack(0xf9000000, 9, pos + 16)
            before += slot.u32(0x9100c000) + slot.u32(0x910003e1 | (pos << 10)) + slot.u32(0x910003e2 | (out << 10))
            after = slot.arm_stack(0xf9400000, 0, out) + slot.u32(0x8b000260)
        else:
            before = bytes.fromhex("b3029540 93820204") + slot.rv_store(5, pos)
            before += bytes.fromhex("8568 93888873 a698 83b20800 a102") + slot.rv_store(5, pos + 8)
            before += bytes.fromhex("8568 93888874 a698 83b20800") + slot.rv_store(5, pos + 16)
            before += slot.u32(0x03050513) + slot.rv_stack_address(pos, 11) + slot.rv_stack_address(out, 12)
            after = slot.rv_load(10, out) + slot.u16(0x9526)
        return out, before, after
    part, stride = {MESSAGE: (224, 96), STREAM: (136, None), PEER: (120, 240)}[name]
    out = pos + 24
    if isa == "x86_64":
        enc = slot.x86_stack
        before = enc(0x89, 7, pos) + bytes.fromhex("488b83") + slot.u32(part + 8)
        before += bytes.fromhex("488b7b78" if name == PEER else "488bbb") + (
            b"" if name == PEER else slot.u32(part))
        before += bytes.fromhex("4801df") + enc(0x89, 0, pos + 8)
        before += bytes.fromhex("488b83a8000000") if stride is None else bytes.fromhex("48c7c0") + slot.u32(stride)
        before += enc(0x89, 0, pos + 16) + enc(0x8d, 6, pos) + enc(0x8d, 2, out)
        after = enc(0x8b, 0, out) + bytes.fromhex("4883f8ff")
    elif isa == "arm64":
        load = lambda r, d: slot.u32(0xf9400260 | (d // 8 << 10) | r)
        before = slot.arm_stack(0xf9000000, 0, pos) + load(0, part) + load(9, part + 8)
        before += slot.u32(0x8b000260) + slot.arm_stack(0xf9000000, 9, pos + 8)
        before += load(9, 168) if stride is None else slot.u32(0xd2800009 | stride << 5)
        before += slot.arm_stack(0xf9000000, 9, pos + 16)
        before += slot.u32(0x910003e1 | (pos << 10)) + slot.u32(0x910003e2 | (out << 10))
        after = slot.arm_stack(0xf9400000, 0, out) + slot.u32(0xb100041f)
    else:
        before = slot.rv_store(10, pos) + slot.u32(0x4b283 | ((part + 8) << 20))
        before += slot.u16({PEER: 0x7ca8, STREAM: 0x64c8, MESSAGE: 0x70e8}[name])
        before += slot.u16(0x9526) + slot.rv_store(5, pos + 8)
        before += slot.u32(0x0a84b283 if stride is None else 0x293 | stride << 20)
        before += slot.rv_store(5, pos + 16) + slot.rv_stack_address(pos, 11) + slot.rv_stack_address(out, 12)
        after = slot.rv_load(10, out) + slot.u16(0x52fd)
    return out, before, after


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

            leaves = {name: entry(name) for name in (PEER, STREAM, MESSAGE, OPENING, LIST, FREE)}
            verified = {name: [] for name in leaves}
            for caller, expected in CALLS.items():
                symbol = obj.functions[caller]
                start = entry(caller)
                text = read(start, symbol.size)
                sites = []
                for name, leaf in leaves.items():
                    out, before, after = wrapper(caller, isa, name)
                    # Both stream lookups use the same query layout. Match by
                    # order as well as decoding the concrete destination below.
                    peers = (OPENING, STREAM) if name in (OPENING, STREAM) else (name,)
                    group = [fn for fn in expected if fn in peers]
                    starts = slot.locate(text, before, {"x86_64": 1, "arm64": 4, "riscv64": 2}[isa])
                    ac.require(len(starts) == len(group), f"{path}: {caller} wrong setup count for {peers}")
                    setup = [off for off, fn in zip(starts, group) if fn == name]
                    actual = slot.decoded_calls(isa, text, start, leaf)
                    ac.require(actual == setup, f"{path}: {caller} transfers {actual} to {name}, setups {setup}")
                    sites.extend((off, name) for off in setup)
                sites.sort()
                ac.require(tuple(fn for _, fn in sites) == expected, f"{path}: {caller} sites {sites}")
                for off, name in sites:
                    out, _, after = wrapper(caller, isa, name)
                    site = start + off
                    resume = site + slot.CALL_BYTES[isa]
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == leaves[name] and (not after or read(resume, len(after)) == after),
                               f"{path}: {caller} wrong destination or restore")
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
        for name in (PEER, STREAM, MESSAGE, OPENING, LIST, FREE):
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
