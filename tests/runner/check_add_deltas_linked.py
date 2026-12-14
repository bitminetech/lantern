#!/usr/bin/env python3
"""Bind the Phase 0 delta accumulator, all eight argument setups and their failure transfers."""
import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_zero_deltas_linked import status_branch
import check_node_store_slot_linked as slot
from check_get_seed_linked import function_image, profiles, signed_call
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses


ROOT = "lantern_add_deltas"
CALLER = "lantern_phase0_get_attestation_deltas"


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "phase0", name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    branches = [(16, 60, 0x00038063), (32, 76, 0x01cee063), (36, 44, 0x000f0063),
                (56, 16, 0x63), (60, 72, 0x000f1063), (68, 4, 0x63)]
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


def wrapper(isa, preset, penalties):
    # Component rewards and penalties alternate, ending with inclusion rewards
    # and inactivity penalties. The count lives in the BeaconState header.
    main = preset == "mainnet"
    if isa == "x86_64":
        pair = "4c89ef 488b742408" if penalties else "4c89e7 488b3424"
        return bytes.fromhex(pair + " 488d93") + struct.pack("<I", 0x80130 if main else 0x1130)
    if isa == "arm64":
        pair = (0xaa1603e0, 0xaa1a03e1) if penalties else (0xaa1503e0, 0xaa1903e1)
        offset = (0xd2802610, 0xf2a00110) if main else (0xd2822610,)
        return struct.pack(f"<{len(offset)+3}I", *pair, *offset, 0x8b100262)
    pair = (0x8552, 0x85e2) if penalties else (0x854e, 0x85de)
    upper = struct.pack("<I", 0x000808b7) if main else struct.pack("<H", 0x6885)
    return struct.pack("<HH", *pair) + upper + struct.pack("<II", 0x13088893, 0x01148633)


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
            member = "phase0"
            obj = get_object(directory, preset, "", member, os_name, isa)
            name = ROOT
            anchor = CALLER
            leaf = (named(ROOT) if isa == "riscv64" else
                    named(prefix + anchor) + obj.functions[name].offset - obj.functions[anchor].offset)
            sites = []
            start = named(prefix + CALLER)
            text = read(start, obj.functions[CALLER].size)
            positions = sorted(slot.decoded_calls(isa, text, start, leaf))
            ac.require(len(positions) == 8, f"{path}: wrong {CALLER} sites {positions}")
            failures = set()
            for i, off in enumerate(positions):
                before = wrapper(isa, preset, i % 2 == 1)
                site = start + off
                resume = site + slot.CALL_BYTES[isa]
                dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                           f"{path}: wrong transfer to {name}")
                ac.require(off >= len(before) and text[off-len(before):off] == before,
                           f"{path}: wrong {CALLER} setup at {site:#x}")
                if i < 7:
                    delta, size = status_branch(isa, read(resume, 9))
                    failure = resume + delta
                    failures.add(failure)
                    ac.require(resume + size <= failure < start + len(text), f"{path}: failure outside caller")
                else:
                    # The last call falls through to the common status-preserving return.
                    failure = resume
                    ac.require(failures == {resume}, f"{path}: failure does not reach the common return")
                    epilogue = {
                        "x86_64": bytes.fromhex("4883c438 415f 415e 415d 415c 5d 5b c3"),
                        "arm64": struct.pack("<7I", 0xa94573fb, 0xa9446bf9, 0xa94363f7, 0xa9425bf5,
                                             0xa94153f3, 0xa8c77bfd, 0xd65f03c0),
                        "riscv64": struct.pack("<13H", 0x60c2, 0x64e2, 0x7902, 0x79a2, 0x7a42, 0x7ae2,
                                               0x6b06, 0x6ba6, 0x6c46, 0x6ce6, 0x7d06, 0x6165, 0x8082),
                    }[isa]
                    ac.require(read(resume, len(epilogue)) == epilogue, f"{path}: unexpected return")
                sites.append(dict(caller=CALLER, entry=start, site=site, resume=resume, failure=failure,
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
