#!/usr/bin/env python3
"""Bind the indexed signature lookup, ordered key inputs and checked result in each fork."""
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
from check_sha256_at_linked import patch_local
from check_get_seed_linked import function_image, profiles, signed_call
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses


ROOT = "lantern_sig_find_indexed"
CALLER = "lantern_indexed_attestation_valid"
FORKS = ("phase0", "altair", "bellatrix", "capella", "deneb", "electra", "fulu", "gloas")


BRANCHES = [(8, 240),
            (20, 212),
            (32, 212),
            (56, 212),
            (68, 40),
            (80, 196),
            (124, 212),
            (136, 212),
            (148, 212),
            (160, 212),
            (172, 212),
            (184, 212),
            (192, 76),
            (236, 8)]


def op(site):
    return "R_RISCV_JAL" if site in (192,236) else "R_RISCV_BRANCH"


@cache
def image(target, preset, fork, name):
    code, relocs = function_image(target, preset, fork, name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    ac.require(relocs == [(off, f".local+{to:#x}", op(off)) for off, to in BRANCHES],
               f"{name}: unexpected local branches")
    code = bytearray(code)
    for off, to in BRANCHES:
        if op(off) == "R_RISCV_BRANCH":
            patch_local(code, off, op(off), to)
            continue
        ac.require(code[off:off+4] == bytes.fromhex("6f000000"), "expected JAL x0")
        delta = (to-off) & 0x1fffff
        word = (0x6f | (delta >> 20) << 31 | ((delta >> 1) & 1023) << 21
                | ((delta >> 11) & 1) << 20 | (delta & 0xff000))
        code[off:off+4] = word.to_bytes(4, "little")
    ac.check_riscv_instruction_boundaries(code)
    return bytes(code)

def wrapper(isa, preset):
    # Reuse the G1Point space for the count, message, signature and answer.
    # Validators start at the offset stored in the preset-specific field.
    hx = bytes.fromhex
    full = preset == "mainnet"
    if isa == "x86_64":
        before = hx("4883c720 4c89bc2490000000")
        for i in range(8):
            if i < 2:
                before += hx("f30f6f4424") + bytes([96+16*i])
            else:
                before += hx("f30f6f85") + struct.pack("<I", 152+16*(i-2))
            before += hx("f30f7f8424") + struct.pack("<I", 152+16*i)
        before += hx("488db42490000000 4c89f2 488b8b") + struct.pack("<I", 0x80128 if full else 0x1128)
        before += hx("488d0c0b 4c8d842418010000")
        return 280, before, hx("4885c0 7546 488b942418010000 4885d2 7816 49895500")
    if isa == "arm64":
        before = hx("60830091 fa6b00f9 e51b4aa9 e59b0da9 e51b4ba9 e59b0ea9 "
                    "859a49a9 e59b0fa9 859a4aa9 e59b10a9 859a4ba9 e59b11a9 "
                    "859a4ca9 e59b12a9 859a4da9 e59b13a9 859a4ea9 e59b14a9 e1430391 e20319aa")
        before += hx("102580d2 1001a0f2 636a70f8 102680d2 1001a0f2 696a70f8" if full else "639648f9 699a48f9")
        before += hx("6302038b 63000091 e4630591")
        return 344, before, hx("400200b5 e1af40f9 2101f8b7 c10200f9")
    before = hx("93020002 33855c00 e2f8 8662 96fc a662 16e1 c662 16e5 e662 16e9 "
                "83328909 16ed 8332090a 16f1 8332890a 16f5 8332090b 16f9 "
                "8332890b 16fd 8332090c 96e1 8332890c 96e5 8332090d 96e9 "
                "8332890d 96ed 8332090e 96f1 8332890e 96f5 8332090f 96f9 8c18 5e86")
    upper = hx("b7080800" if full else "8568")
    before += upper + hx("93880813 a698 83b20800") + upper + hx("93888812 a698 83b60800 a696 b686 b819")
    return 248, before, hx("1ded ee75 63c10502 2330ba00")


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
            forks = FORKS
            anchors = {f: named(prefix + f"lantern_{f}_node_import") for f in forks}
            for member in forks:
                obj = get_object(directory, preset, "", member, os_name, isa)

                def address(name):
                    if isa != "riscv64":
                        anchor = f"lantern_{member}_node_import"
                        return anchors[member] + obj.functions[name].offset - obj.functions[anchor].offset
                    if name not in (ROOT, CALLER):
                        return named(f"lantern_{member}_" + name.removeprefix("lantern_"))
                    owners = sorted(anchors.values())
                    values = sorted(syms[name])
                    ac.require(len(values) == len(owners), f"{path}: {name} multiplicity")
                    return values[owners.index(anchors[member])]

                name = ROOT
                leaf = address(name)
                sites = []
                for caller in (CALLER,):
                    start = address(caller)
                    text = read(start, obj.functions[caller].size)
                    positions = slot.decoded_calls(isa, text, start, leaf)
                    ac.require(len(positions) == 1, f"{path}: wrong {caller} sites {positions}")
                    for off in positions:
                        out, before, after = wrapper(isa, preset)
                        site = start + off
                        resume = site + slot.CALL_BYTES[isa]
                        dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                        ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                                   f"{path}: wrong transfer to {name}")
                        ac.require(off >= len(before) and text[off-len(before):off] == before and
                                   read(resume, len(after)) == after, f"{path}: wrong {caller} setup")
                        sites.append(dict(caller=caller, entry=start, site=site, resume=resume,
                                          displacement=disp, operand=operand.hex(), output_offset=out))
                body = image(target, preset, member, name)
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
