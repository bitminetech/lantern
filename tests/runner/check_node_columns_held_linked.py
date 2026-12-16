#!/usr/bin/env python3
"""Bind the column lookup to linked callers and both core profiles."""
import argparse
import hashlib
import json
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

LOOKUP = "lantern_node_columns_held"
# Bytes of SP allocation on x86/Arm, RISC-V stack adjustment and RA save.
LAYOUT = {
    "lantern_node_api_event": (120, 192, "317186f0"),
    "lantern_node_envelope_gossip": (72, 112, "597106e8"),
    "lantern_node_lacks_sidecars": (104, 176, "717186e8"),
    "lantern_node_blob_added": (40, 48, "797106f0"),
    "lantern_node_sidecar_retry": (120, 192, "317186f0"),
    "lantern_node_envelope_response": (56, 128, "357186e0"),
}
CALLS = {name: (LOOKUP,) for name in LAYOUT}


def image(target, preset, name):
    code, relocs = function_image(target, preset, None, name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    from check_sha256_at_linked import patch_local
    sites = ((16, 56), (180, 12))
    ac.require(relocs == [(off, f".local+0x{dst:x}", "R_RISCV_BRANCH") for off, dst in sites],
               f"{name}: unexpected loop branches")
    code = bytearray(code)
    for off, dst in sites:
        patch_local(code, off, "R_RISCV_BRANCH", dst)
    ac.check_riscv_instruction_boundaries(code)
    return bytes(code)


def wrapper(raw, name, isa):
    x86, arm, rv = LAYOUT[name]
    short = name == "lantern_node_blob_added"
    retry = name == "lantern_node_sidecar_retry"
    # API reuses the inactive current-slot scratch after its two live locals.
    shifted = retry or name == "lantern_node_api_event"
    # The node slice starts at Node_blobs (256). The root is the original
    # first argument. Retry consumes both words directly, all others test zero.
    if isa == "x86_64":
        tmp = 0 if short else 48 if shifted else 32
        frame = b"" if short else bytes.fromhex("53554154415541564157")
        frame += bytes.fromhex("4883ec") + bytes([x86])
        before = bytes.fromhex("4889fe 488bbb00010000 4801df 488d9300010000") + slot.x86_stack(0x8d, 1, tmp)
        after = slot.x86_stack(0x8b, 9, tmp) + slot.x86_stack(0x8b, 6, tmp + 8)
        after += bytes.fromhex("4c094c2420 4809742428" if retry else "4c89c8 4809f0 0f94c0 0fb6c0")
    elif isa == "arm64":
        tmp = 16 if short else 112 if shifted else 96
        frame = slot.u32(0xa9807bfd | ((-arm // 8 & 127) << 15)) + bytes.fromhex("fd030091")
        if not short:
            frame += bytes.fromhex("f35301a9 f55b02a9 f76303a9 f96b04a9 fb7305a9")
        before = bytes.fromhex("e10300aa 608240f9 6002008b 62020491") + slot.u32(0x910003e3 | (tmp << 10))
        after = slot.u32(0xa94047eb | ((tmp // 8) << 15))
        after += bytes.fromhex("e92b46a9 29010baa 4a0111aa e92b06a9" if retry else "600111aa 1f0000f1 e0179f9a")
    else:
        tmp = 16 if shifted else 0
        frame = bytes.fromhex(rv)
        before = bytes.fromhex("aa85 03b50410 2695 13860410") + slot.rv_stack_address(tmp, 13)
        after = slot.rv_load(29, tmp) + slot.rv_load(30, tmp + 8)
        after += bytes.fromhex("8262 b3e2d201 16e0 a262 b3e2e201 16e4" if retry else "33e5ee01 13351500")
    ac.require(raw.startswith(frame), f"{name}: wrong caller frame")
    return frame, tmp, before, after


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

            leaves = {name: entry(name) for name in (LOOKUP,)}
            verified = {name: [] for name in leaves}
            for caller, expected in CALLS.items():
                symbol = obj.functions[caller]
                start = entry(caller)
                text = read(start, symbol.size)
                sites = []
                for name, leaf in leaves.items():
                    frame, record, before, after = wrapper(ac.chunk(obj.text, symbol.offset, symbol.size), caller, isa)
                    ac.require(text.startswith(frame), f"{path}: {caller} frame changed")
                    setup = slot.locate(text, before, 1) if name in expected else []
                    actual = slot.decoded_calls(isa, text, start, leaf)
                    ac.require(actual == setup, f"{path}: {caller} transfers {actual} to {name}, setups {setup}")
                    sites.extend((off, name) for off in setup)
                sites.sort()
                ac.require(tuple(fn for _, fn in sites) == expected, f"{path}: {caller} sites {sites}")
                for off, name in sites:
                    site = start + off
                    resume = site + slot.CALL_BYTES[isa]
                    ac.require(read(resume, len(after)) == after, f"{path}: {caller} wrong result reload")
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == leaves[name],
                               f"{path}: {caller} wrong destination")
                    ac.require(isa != "riscv64" or (site + disp) % 2 == 0, "odd JALR address")
                    verified[name].append(dict(caller=caller, entry=start, site=site, resume=resume,
                                               displacement=disp, operand=operand.hex(), node_query_offset=256,
                                               output_offset=record))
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
        for name in (LOOKUP,):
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
