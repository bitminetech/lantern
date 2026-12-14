#!/usr/bin/env python3
"""Bind Gloas container limits to linked callers and both core profiles."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
import check_node_store_slot_linked as slot
from check_get_seed_linked import function_image, patched_branch, profiles, signed_call
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses

BLOCK = "lantern_verify_block_body_operation_limits"
REQUESTS = "lantern_verify_execution_requests_limits"
CALLER = "lantern_gloas_validate_beacon_block_gossip"

# PART loads the offset and byte size, then forms the address relative to
# the enclosing container. The request list follows the sync aggregate.
SETUP = {
    "x86_64": ("498b4760498b7f584c01ff", "488b88f8010000488bb8f00100004801c7",
               "488b88c0010000488bb8b80100004801c7"),
    "arm64": ("602f40f9693340f96003008b", "20f940f92afd40f92001008b", "20dd40f92ae140f92001008b"),
    "riscv64": ("83b20c0603b58c056695", "03b3821f03b5021f1695", "03b3021c03b5821b1695"),
}


def linked_body(target, preset, name):
    body, relocs = function_image(target, preset, "gloas", name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return body
    branch_sites = (6, 16, 28, 38) if name == REQUESTS else range(6, 67, 10)
    reject = len(body) - 6
    ac.require(relocs == [(i, f".local+0x{reject:x}", "R_RISCV_BRANCH") for i in branch_sites],
               f"{name}: unexpected local branch targets")
    code = bytearray(body)
    for i in branch_sites:
        ac.require(code[i:i + 4] == bytes.fromhex("63605300"), f"{name}: wrong comparison")
        patched_branch(code, i, reject)
    ac.check_riscv_instruction_boundaries(code)
    return bytes(code)


def transfer(isa, preset, name, start, text, leaf, read):
    before = bytes.fromhex(SETUP[isa][0 if name == BLOCK else 1 if preset == "mainnet" else 2])
    positions = slot.decoded_calls(isa, text, start, leaf)
    ac.require(len(positions) == 1, f"{name}: expected one direct call")
    off, = positions
    ac.require(off >= len(before) and text[off - len(before):off] == before,
               f"{name}: incorrect input address sequence")
    site = start + off
    resume = site + slot.CALL_BYTES[isa]
    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
    ac.require(dest == leaf and resume + 4 <= start + len(text), f"{name}: incorrect transfer")
    if isa == "x86_64":
        test = read(resume, 5) == bytes.fromhex("4885c00f85")
    elif isa == "arm64":
        test = int.from_bytes(read(resume, 4), "little") & 0xff00001f == 0xb5000000
    else:
        ac.require((site + disp) % 2 == 0, "odd JALR address")
        test = int.from_bytes(read(resume, 4), "little") & 0x01fff07f == 0x51063
    ac.require(test, f"{name}: missing branch on nonzero status")
    return [dict(caller=CALLER, entry=start, site=site, resume=resume,
                 displacement=disp, operand=operand.hex())]


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    os_name, isa = target.split("-")
    reports = []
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
            obj = archive_object(directory, preset, "", "gloas", os_name, isa)
            start = named(prefix + CALLER)
            text = read(start, obj.functions[CALLER].size)
            for name in (BLOCK, REQUESTS):
                leaf = (named(name) if isa == "riscv64" else
                        start + obj.functions[name].offset - obj.functions[CALLER].offset)
                sites = transfer(isa, preset, name, start, text, leaf, read)
                profile = "lx" if prefix or accelerated else "scalar"
                body = linked_body(target, preset, name)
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
                    stem = "block-limits" if name == BLOCK else "request-limits"
                    (directory / f"{stem}-{preset}-{profile}.bin").write_bytes(body)
                entries.append(dict(name=name, profile=profile, address=leaf, bias=bias, calls=sites,
                                    body_sha256=hashlib.sha256(body).hexdigest()))
        for name in (BLOCK, REQUESTS):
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
