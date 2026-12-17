#!/usr/bin/env python3
"""Bind the signature lookup with the packed signed gossip query and status checks in each fork."""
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


ROOT = "lantern_sig_find"
CALLER = "lantern_verify_signed_cached"
FORKS = ("phase0", "altair", "bellatrix", "capella", "deneb", "electra", "fulu", "gloas")


BRANCHES = [(8, 108), (32, 92), (44, 92), (68, 92), (76, 52), (104, 8)]


def op(site):
    return "R_RISCV_JAL" if site in (104,) else "R_RISCV_BRANCH"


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

def wrapper(isa):
    # Null cache skips lookup. Add PUBKEY_SIGS to the cache and write
    # count one ahead of the computed root. Copy the signature then the key.
    # Check the returned status before loading the answer and testing for miss.
    hx = bytes.fromhex
    if isa == "x86_64":
        before = hx("488b7c2448 4885ff 0f84bf000000 4883c720 48c744246001000000 4c8b8c2430010000")
        for start, count in ((136, 6), (232, 3)):
            if count == 3:
                before += hx("4c8b4c2440")
            for i in range(count):
                before += hx("f3410f6f41") + bytes([16*i]) if i else hx("f3410f6f01")
                before += hx("f30f7f8424") + struct.pack("<I", start+16*i)
        return 80, before + hx("488d742460 488d542450"), hx("4885c0 752b 488b542450 4885d2 7802 eb1f")
    if isa == "arm64":
        before = hx("e03740f9 c00300b4 00800091 230080d2 e34300f9 e31345a9 "
                    "851840a9 e59b0aa9 851841a9 e59b0ba9 851842a9 e59b0ca9 "
                    "851843a9 e59b0da9 851844a9 e59b0ea9 851845a9 e59b0fa9 "
                    "651840a9 e59b10a9 651841a9 e59b11a9 651842a9 e59b12a9 e1030291 e2c30191")
        return 112, before, hx("000100b5 e13b40f9 4100f8b7 05000014")
    before = hx("6665 49c9 93020002 1695 8542 96f8 a662 "
                "03b30200 1aed 03b38200 1af1 03b30201 1af5 03b38201 1af9 "
                "03b30202 1afd 03b38202 9ae1 03b30203 9ae5 03b38203 9ae9 "
                "03b30204 9aed 03b38204 9af1 03b30205 9af5 03b38205 9af9 8662 "
                "03b30200 9afd 03b38200 1ae2 03b30201 1ae6 03b38201 1aea "
                "03b30202 1aee 03b38202 1af2 8c18 9010")
    return 96, before, hx("09ed 8675 63c30500 09a8")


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
                        out, before, after = wrapper(isa)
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
