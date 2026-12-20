#!/usr/bin/env python3
"""Bind fork-choice scores to every variant and the queries, result slots and status tests in both callers."""
import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import sys
import struct

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
import check_node_store_slot_linked as slot
from check_get_seed_linked import function_image, profiles, signed_call
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses
from check_sha256_at_linked import patch_local

ROOT = "lantern_attestation_score"


@cache
def image(target, preset, member, symbol=ROOT):
    raw, relocs = function_image(target, preset, member, symbol)
    code = bytearray(raw)
    for off, label, kind in relocs:
        ac.require(target == "linux-riscv64" and label.startswith(".local+"), "nonlocal relocation")
        to = int(label.split("+")[1], 0)
        ac.require(to % 4 == 0 and 0 <= to < len(raw), "invalid transfer")
        if kind == "R_RISCV_BRANCH":
            patch_local(code, off, kind, to)
        else:
            ac.require(kind == "R_RISCV_JAL" and code[off:off+4].hex() == "6f000000", "expected JAL x0")
            d = (to-off) & 0x1fffff
            word = 0x6f | ((d >> 20) << 31) | ((d >> 1) & 1023) << 21 | ((d >> 11) & 1) << 20 | (d & 0xff000)
            code[off:off+4] = word.to_bytes(4, "little")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return bytes(code)


def callers(fork):
    return {
        "lantern_weight": ("self", "weak") if fork == "gloas" else ("old",),
        "lantern_get_proposer_head": ("head", "parent"),
    }


def query_setup(isa, preset, member, field):
    # Store the byte offset of the target relative to the block array.
    # Selector 3 is the pre-Gloas case. The weak-parent score is written
    # directly into the second word of the subsequent boost query.
    stride = 576 if preset == "mainnet" else 328
    weak = field == "weak"
    tag = 2 if member == "gloas" else 3
    if isa == "x86_64":
        start = {"old": "4889fb4889f5", "self": "4889df4889ee", "weak": "48895424304889df",
                 "head": "4889df4889ee", "parent": "4889df488b3424"}[field]
        mul = bytes.fromhex(start + "4869c6") + struct.pack("<I", stride)
        if weak:
            return mul + bytes.fromhex("488944243848c744244002000000488d742438488d542428"), 40
        mode = "4c89642428" if field == "self" else f"48c7442428{tag:02x}000000"
        return mul + bytes.fromhex("4889442420" + mode + "488d742420488d542430"), 48
    if isa == "arm64":
        start = {"old": "f30300aaf40301aa", "self": "e00313aae10314aa", "weak": "eb3b00f9e00313aae1030aaa",
                 "head": "e00313aae10314aa", "parent": "e00313aae10319aa"}[field]
        mul = bytes.fromhex(start) + struct.pack("<II", 0xd2800009 | (stride << 5), 0x9b097c29)
        if weak:
            return mul + bytes.fromhex("e93f00f9490080d2e94300f9e1e30191e2a30191"), 104
        mode = "f53700f9" if field == "self" else ("490080d2" if tag == 2 else "690080d2") + "e93700f9"
        return mul + bytes.fromhex("e93300f9" + mode + "e1830191e2c30191"), 112
    start = {"old": "aa842e89", "self": "2685ca85", "weak": "1ee826859a85",
             "head": "2685ca85", "parent": "2685de85"}[field]
    mul = bytes.fromhex(start) + struct.pack("<II", 0x293 | (stride << 20), 0x025582b3)
    if weak:
        return mul + bytes.fromhex("16ec894216f02c083000"), 8
    mode = "4ee4" if field == "self" else ("8942" if tag == 2 else "8d42") + "16e4"
    return mul + bytes.fromhex("16e0" + mode + "8a851008"), 16


def status_check(isa, field, after):
    if isa == "x86_64":
        short = after.startswith(bytes.fromhex("4885c075"))
        ac.require(short or after.startswith(bytes.fromhex("4885c00f85")), "score must test rax")
        delta, load = (5 if short else 9), "488b542430"
        jump = int.from_bytes(after[4:5] if short else after[5:9], "little", signed=True)
    elif isa == "arm64":
        word = int.from_bytes(after[:4], "little")
        ac.require(word & 0xff00001f == 0xb5000000, "score must branch on nonzero x0")
        delta, load = 4, "e13b40f9"
        jump = ((word >> 5) & 0x7ffff) * 4 - 4
    else:
        word = int.from_bytes(after[:4], "little")
        short = word & 3 != 3
        ac.require((word & 0xe383 == 0xe101) if short else (word & 0x01fff07f == 0x51063),
                   "score must branch on nonzero a0")
        delta, load = (2 if short else 4), "c265"
        if short:
            jump = (((word >> 3) & 3) << 1 | ((word >> 10) & 3) << 3 |
                    ((word >> 2) & 1) << 5 | ((word >> 5) & 3) << 6 | ((word >> 12) & 1) << 8) - 2
        else:
            jump = (((word >> 8) & 15) << 1 | ((word >> 25) & 63) << 5 |
                    ((word >> 7) & 1) << 11 | ((word >> 31) & 1) << 12) - 4
    result = bytes.fromhex(load) if field != "weak" else bytes.fromhex({
        "x86_64": "488dbb00010000", "arm64": "60020491", "riscv64": "13850410"}[isa])
    ac.require(after[delta:].startswith(result) and len(result) <= jump < len(after)-delta,
               "score result consumption or failure transfer differs")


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
            forks = ac.FORKS
            anchors = {f: named(prefix + f"lantern_{f}_node_import") for f in forks}
            for member in forks:
                obj = get_object(directory, preset, "", member, os_name, isa)

                def address(name):
                    if isa != "riscv64":
                        anchor = f"lantern_{member}_node_import"
                        return anchors[member] + obj.functions[name].offset - obj.functions[anchor].offset
                    owners = sorted(anchors[f] for f in forks if name == ROOT or name in callers(f))
                    values = sorted(syms[name])
                    ac.require(len(values) == len(owners), f"{path}: {name} multiplicity")
                    return values[owners.index(anchors[member])]

                name = ROOT
                leaf = address(name)
                sites = []
                for caller, fields in callers(member).items():
                    start = address(caller)
                    text = read(start, obj.functions[caller].size)
                    positions = slot.decoded_calls(isa, text, start, leaf)
                    ac.require(len(positions) == len(fields), f"{path}: wrong {caller} sites {positions}")
                    for off, field in zip(positions, fields):
                        site = start + off
                        resume = site + slot.CALL_BYTES[isa]
                        dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                        ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                                   f"{path}: wrong transfer to {name}")
                        before, out = query_setup(isa, preset, member, field)
                        status_check(isa, field, text[resume-start:])
                        ac.require(off >= len(before) and text[off-len(before):off] == before, f"{path}: wrong {caller} setup")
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
                if bodies and app and member == "gloas":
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
