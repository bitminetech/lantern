#!/usr/bin/env python3
"""Bind the envelope lookup to linked callers and both core profiles."""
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

LOOKUP = "lantern_node_db_envelope"
CALLS = {"lantern_node_request": (LOOKUP, LOOKUP), "lantern_node_api_envelope": (LOOKUP,)}


def image(target, preset, name):
    code, relocs = function_image(target, preset, None, name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    from check_sha256_at_linked import patch_local
    sites = (12, 20, 52)
    ac.require(relocs == [(off, ".local+0x54", "R_RISCV_BRANCH") for off in sites],
               f"{name}: unexpected miss branches")
    code = bytearray(code)
    for off in sites:
        patch_local(code, off, "R_RISCV_BRANCH", 84)
    ac.check_riscv_instruction_boundaries(code)
    return bytes(code)


def wrapper(raw, name, isa):
    if name == "lantern_node_api_envelope":
        # FRAME 32 keeps the view, db_find_root slot and result in separate words.
        # Arm has a 16-byte frame record below the locals.
        frame, offset, before, after = {
            "x86_64": ("4883ec28", 8, "488bbbd0010000 4801df 488d742408 488d542410", "488b442410"),
            "arm64": ("fd7bbda9 fd030091", 24, "60ea40f9 6002008b e1630091 e2830091", "e01340f9"),
            "riscv64": ("7971 06f0", 8, "03b5041d 2695 2c00 1008", "4265"),
        }[isa]
        ac.require(raw.startswith(bytes.fromhex(frame)), f"{name}: unexpected API frame")
        return bytes.fromhex(frame), offset, bytes.fromhex(before), bytes.fromhex(after)
    shape = {"arm64": slot.arm_wrapper, "x86_64": slot.x86_wrapper, "riscv64": slot.rv_wrapper}[isa]
    prologue, local, _, _, _ = shape(raw, name)
    # Save the slot, form node + Node_db, pass slot and output in two
    # adjacent words in the request frame, then reload the returned ID.
    expected, before, after = {
        "x86_64": (208, "4889bc24d0000000 488bbbd0010000 4801df 488db424d0000000 488d9424d8000000",
                   "488b8424d8000000"),
        "arm64": (272, "e08b00f9 60ea40f9 6002008b e1430491 e2630491", "e08f40f9"),
        "riscv64": (208, "aae9 03b5041d 2695 8c09 b009", "6e65"),
    }[isa]
    ac.require(local == expected, f"{name}: unexpected caller frame {local}")
    return prologue, local, bytes.fromhex(before), bytes.fromhex(after)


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
                                               displacement=disp, operand=operand.hex(), slot_offset=record,
                                               output_offset=record+8))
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
