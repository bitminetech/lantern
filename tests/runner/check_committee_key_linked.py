#!/usr/bin/env python3
"""Bind the committee key, three seed calls and their argument frames in each fork."""
import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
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


ROOT = "lantern_committee_key"
KEY_SUM = "lantern_attestation_key_sum"
FORKS = ("phase0", "altair", "bellatrix", "capella", "deneb", "electra", "fulu", "gloas")


def callers(isa):
    return {"lantern_get_committee_count_per_slot": (96, 0),
            "lantern_get_beacon_committee": (176, 72),
            KEY_SUM: (800 if isa == "arm64" else 832,
                      {"x86_64": 144, "arm64": 688, "riscv64": 112}[isa])}


BRANCHES = [(12, 40), (24, 100), (36, 44), (44, 100), (60, 100), (96, 116)]


def op(site):
    return "R_RISCV_JAL" if site in (36, 96) else "R_RISCV_BRANCH"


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


def wrapper(isa, key):
    hx = bytes.fromhex
    if isa == "x86_64":
        args = {0: "4889df 4889ee 488d542420",
                72: "4889df 488d742420 488d542468",
                144: "4889df 488d742420 488d9424b0000000"}
        return hx(args[key]), hx("c7422001000000 4889d1 4883c220"), 9, key + 32
    if isa == "arm64":
        args = {0: "e00313aa e10314aa e2830191",
                72: "e00313aa e1830191 e2a30291",
                688: "e00313aa e1830a91 e2430c91"}
        return hx(args[key]), hx("29008052 492000b9 e30302aa 42800091"), 4, key + 96
    args = {0: "2685 ca85 0a86", 72: "2685 8a85 b000", 112: "2685 8a85 9018"}
    return hx(args[key]), hx("8542 23205602 b286 13060602"), 2 if not key else 4, key


def failure(isa, read, start, size):
    code = read(start, size)
    if isa == "x86_64":
        ac.require(code[:5] == bytes.fromhex("4885c0 0f85"), "expected status test and JNE")
        return start + 9 + int.from_bytes(code[5:], "little", signed=True)
    x = int.from_bytes(code, "little")
    if isa == "arm64":
        ac.require(x & 0xff00001f == 0xb5000000, "expected CBNZ x0")
        return start + (x >> 5 & 0x7ffff) * 4
    if size == 2:
        ac.require(x & 0xe383 == 0xe101, "expected C.BNEZ a0")
        return start + ((x >> 12 & 1) << 8 | (x >> 10 & 3) << 3 | (x >> 5 & 3) << 6 |
                        (x >> 3 & 3) << 1 | (x >> 2 & 1) << 5)
    ac.require(x & 0x1fff07f == 0x51063, "expected BNE a0, zero")
    return start + ((x >> 31) << 12 | (x >> 25 & 63) << 5 | (x >> 8 & 15) << 1 | (x >> 7 & 1) << 11)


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
                    if name not in (ROOT, KEY_SUM):
                        return named(f"lantern_{member}_" + name.removeprefix("lantern_"))
                    owners = sorted(anchors.values())
                    values = sorted(syms[name])
                    ac.require(len(values) == len(owners), f"{path}: {name} multiplicity")
                    return values[owners.index(anchors[member])]

                name = ROOT
                leaf = address(name)
                sites = []
                for caller, (local, key) in callers(isa).items():
                    start = address(caller)
                    text = read(start, obj.functions[caller].size)
                    positions = slot.decoded_calls(isa, text, start, leaf)
                    ac.require(len(positions) == 1, f"{path}: wrong {caller} sites {positions}")
                    for off in positions:
                        args, domain, size, out = wrapper(isa, key)
                        site = start + off
                        resume = site + slot.CALL_BYTES[isa]
                        dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                        ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                                   f"{path}: wrong transfer to {name}")
                        seed_end = site - len(args) - size
                        seed_site = seed_end - slot.CALL_BYTES[isa]
                        seed, _, _ = signed_call(isa, read, seed_site, int(isa == "x86_64"))
                        setup = args + domain
                        ac.require(seed_site >= start + len(setup) and seed == address("lantern_get_seed") and
                                   read(seed_site-len(setup), len(setup)) == setup and
                                   read(site-len(args), len(args)) == args, f"{path}: wrong {caller} setup")
                        fallback = failure(isa, read, seed_end, size)
                        ac.require(resume + size < fallback < start + len(text) and
                                   failure(isa, read, resume, size) == fallback, f"{path}: bad status handling")
                        sites.append(dict(caller=caller, entry=start, site=site, resume=resume,
                                          displacement=disp, operand=operand.hex(), output_offset=out,
                                          seed_site=seed_site, seed=seed, fallback=fallback))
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
