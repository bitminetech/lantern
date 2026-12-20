#!/usr/bin/env python3
"""Bind the Gloas indexed payload vote, its caller and the terminal sort transfer."""
import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_sha256_at_linked import patch_local
import check_node_store_slot_linked as slot
import check_sort_u64_linked as sort
from check_get_seed_linked import function_image, profiles, signed_call, sign_extend
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses



ROOT = "lantern_get_indexed_payload_attestation"
CALLERS = {ROOT: ("lantern_process_payload_attestation",)}


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "gloas", name)
    if target.endswith("-x86_64"):
        ac.require(relocs == [(249, "lantern_sort_u64", "rel32")] and
                   code[248:253] == bytes.fromhex("e900000000"), "expected sort JMP rel32")
        return code[:249] + (-12160-253).to_bytes(4, "little", signed=True) + code[253:]
    if target.endswith("-arm64"):
        ac.require(relocs == [(236, "lantern_sort_u64", "call")] and
                   code[236:240] == bytes.fromhex("00000014"), "expected sort B imm26")
        delta = -(236 + (11104 if preset == "mainnet" else 10848))
        word = 0x14000000 | (delta//4 & 0x3ffffff)
        return code[:236] + word.to_bytes(4, "little") + code[240:]
    edges = [(12,236), (36,244), (52,244), (112,128), (140,108), (152,100)]
    expected = [(off, f".local+{to:#x}", "R_RISCV_BRANCH") for off, to in edges]
    ac.require(relocs == expected + [(232, "lantern_sort_u64", "R_RISCV_JAL")],
               f"{name}: wrong local branches or tail relocation")
    code = bytearray(code)
    for off, to in edges:
        patch_local(code, off, "R_RISCV_BRANCH", to)
    ac.require(code[232:236] == bytes.fromhex("6f000000"), "expected JAL x0")
    delta = -(232 + (10528 if preset == "mainnet" else 10464)) & 0x1fffff
    word = (0x6f | (delta >> 20) << 31 | ((delta >> 1) & 1023) << 21
            | ((delta >> 11) & 1) << 20 | (delta & 0xff000))
    code[232:236] = word.to_bytes(4, "little")
    ac.check_riscv_instruction_boundaries(code)
    return bytes(code)


def wrapper(isa):
    # State, payload vote, config and indexed output. Check the status on return.
    before, after = {
        "arm64": ("e00313aae10314aae20315aae30319aa", "a00000b41f0400f1"),
        "riscv64": ("2685ca854e86de86", "19c58548"),
        "x86_64": ("4889df4889ee4c89e2488b0c24", "4885c0740b4883f801"),
    }[isa]
    return bytes.fromhex(before), bytes.fromhex(after)


def tail(isa, read, start):
    off, prefix = {
        "x86_64": (248, "4889ce4883c610"),
        "arm64": (236, "61400091"),
        "riscv64": (232, "93850601"),
    }[isa]
    site = start + off
    setup = bytes.fromhex(prefix)
    ac.require(read(site-len(setup), len(setup)) == setup, "wrong sort arguments")
    code = read(site, 5 if isa == "x86_64" else 4)
    if isa == "x86_64":
        ac.require(code[0] == 0xe9, "expected JMP rel32")
        dest = site + 5 + int.from_bytes(code[1:], "little", signed=True)
    else:
        v = int.from_bytes(code, "little")
        if isa == "arm64":
            ac.require(v >> 26 == 5, "expected B imm26")
            dest = site + 4 * sign_extend(v & 0x3ffffff, 26)
        else:
            ac.require(v & 4095 == 0x6f, "expected JAL x0")
            imm = (v >> 31) << 20 | (v & 0xff000) | (v >> 20 & 1) << 11 | (v >> 21 & 1023) << 1
            dest = site + sign_extend(imm, 21)
    ac.require(0 < dest < start and dest % 4 == 0, "invalid sort image address")
    return dict(caller=ROOT, entry=start, site=site, operand=code.hex(),
                target=dest, callee=sort.LEAF, transfer="tail")


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    os_name, isa = target.split("-")
    reports = []
    get_object = cache(archive_object)
    for path, preset, accelerated in profiles(directory, target):
        app = path.name.startswith("lantern-")
        if not app and (not all_binaries or "-gloas" not in path.name):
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
            member = "gloas"
            obj = get_object(directory, preset, "", member, os_name, isa)
            def address(symbol):
                if isa == "riscv64":
                    return named(symbol)
                return named(prefix + "lantern_gloas_" + symbol.removeprefix("lantern_"))

            for name in CALLERS:
                leaf = address(name)
                sites = []
                for caller in CALLERS[name]:
                    start = address(caller)
                    text = read(start, obj.functions[caller].size)
                    positions = slot.decoded_calls(isa, text, start, leaf)
                    ac.require(len(positions) == 1, f"{path}: wrong {caller} sites {positions}")
                    for off in positions:
                        before, after = wrapper(isa)
                        site = start + off
                        resume = site + slot.CALL_BYTES[isa]
                        dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                        ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                                   f"{path}: wrong transfer to {name}")
                        ac.require(off >= len(before) and text[off-len(before):off] == before and
                                   read(resume, len(after)) == after, f"{path}: wrong {caller} setup or reload")
                        sites.append(dict(caller=caller, target=dest, caller_sha256=hashlib.sha256(text).hexdigest(), entry=start, site=site, resume=resume,
                                          displacement=disp, operand=operand.hex()))
                body = image(target, preset, name)
                ac.require(read(leaf, len(body)) == body, f"{path}: {prefix}{name} bytes differ")
                jump = tail(isa, read, leaf)
                dest = jump["target"]
                child = sort.image(target, preset, member, sort.LEAF)
                ac.require(dest + len(child) <= leaf and read(dest, len(child)) == child,
                           f"{path}: wrong sort target")
                jump["body_sha256"] = hashlib.sha256(child).hexdigest()
                bias = 0
                if isa == "riscv64":
                    bias = 0 if leaf >= 0x80000000 else 0x80000000
                    ac.require(leaf % 4 == 0 and 0x80000000 <= dest + bias and leaf + bias <= 0x100000000 - len(body),
                               f"{path}: placement outside Sail RAM")
                if isa == "arm64":
                    ac.require(leaf % 4 == 0, f"{path}: unaligned code")
                if isa == "x86_64":
                    ac.require(0 < leaf < 2**47 - len(body), f"{path}: noncanonical entry")
                if bodies and app:
                    stem = "get-indexed-payload-attestation"
                    gap = leaf - dest
                    ac.require(gap + len(body) < 32768, "sort too far from indexed vote")
                    code = gap.to_bytes(8, "little") + child.ljust(gap, b"\0") + body
                    (directory / f"{stem}-{preset}-{profile}.bin").write_bytes(code)
                entries.append(dict(name=name, profile=profile, address=leaf, bias=bias, calls=sites, member=member, tail=jump,
                                    body_sha256=hashlib.sha256(body).hexdigest()))
        for name in CALLERS:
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
