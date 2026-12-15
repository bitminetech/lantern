#!/usr/bin/env python3
"""Bind the bit merge, its caller per fork and both core profiles."""
import argparse
from functools import cache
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

DATA = "lantern_produce_copy_bits"
ATTEST = "lantern_produce_attestations"

@cache
def linked_body(target, preset, fork, name):
    body, relocs = function_image(target, preset, fork, name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return body
    branches = [(16, 84, "63f05300"), (80, 16, "63900300")]
    ac.require(relocs == [(i, f".local+0x{to:x}", "R_RISCV_BRANCH") for i, to, _ in branches],
               f"{name}: unexpected local branch targets")
    code = bytearray(body)
    for i, to, op in branches:
        ac.require(code[i:i + 4] == bytes.fromhex(op), f"{name}: wrong comparison")
        delta = to - i
        ac.require(-4096 <= delta < 4096 and delta % 2 == 0, f"{name}: invalid branch span")
        immediate = (((delta >> 12) & 1) << 31 | ((delta >> 5) & 63) << 25 |
                     ((delta >> 1) & 15) << 8 | ((delta >> 11) & 1) << 7)
        word = int.from_bytes(code[i:i + 4], "little") | immediate
        code[i:i + 4] = word.to_bytes(4, "little")
    ac.check_riscv_instruction_boundaries(code)
    return bytes(code)


def transfer(isa, preset, fork, name, caller, start, text, leaf, read):
    positions = slot.decoded_calls(isa, text, start, leaf)
    expected = 1
    ac.require(len(positions) == expected, f"{fork}/{name}: wrong call count")
    sites = []
    for off in positions:
        site = start + off
        resume = site + slot.CALL_BYTES[isa]
        dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
        ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                   f"{name}: wrong transfer")
        post = fork in ("electra", "fulu", "gloas")
        fixed = (236 if preset == "mainnet" else 229) if post else 228
        if isa == "x86_64":
            move = "4889f7" if post else "488b7c2410"
            head = bytes.fromhex(move + "498db7") + fixed.to_bytes(4, "little") + bytes.fromhex("4883e6f8488d542430")
            tail = bytes.fromhex("eb" if post else "488b4c2430")
        elif isa == "arm64":
            move = "e0030daa" if post else "e00318aa"
            head = bytes.fromhex(move) + (0x91000361 | (fixed << 10)).to_bytes(4, "little") + bytes.fromhex("21f07d92e2a30191")
            tail = bytes.fromhex("eb4340f9" if post else "e93740f9")
        else:
            move = "2e85" if post else "5a85"
            head = bytes.fromhex(move) + (0x000c8593 | (fixed << 20)).to_bytes(4, "little") + bytes.fromhex("e1991008")
            tail = bytes.fromhex("19a0" if post else "c262")
        ac.require(off >= len(head) and text[off-len(head):off] == head and
                   resume+len(tail) <= start+len(text) and read(resume, len(tail)) == tail,
                   f"{fork}/{preset}/{name}: wrong arguments or continuation at {site:#x}")
        sites.append(dict(caller=caller, entry=start, site=site, resume=resume,
                          displacement=disp, operand=operand.hex()))
    return sites


def anchor(fork):
    return f"lantern_{fork}_node_produce_eth1"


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
            forks = ac.FORKS
            addresses = sorted(named(prefix + anchor(f)) for f in forks)
            for fork in forks:
                key = anchor(fork)
                base = named(prefix + key)
                obj = get_object(directory, preset, "", fork, os_name, isa)

                def address(sym):
                    if sym == key:
                        return base
                    if isa != "riscv64":
                        return base + obj.functions[sym].offset - obj.functions[key].offset
                    # RISC-V relaxation moves individual local labels. Pair
                    # each occurrence with the producer in the same fork.
                    values = sorted(syms.get(sym, ()))
                    ac.require(len(values) == len(addresses), f"{path}: {sym} multiplicity")
                    return values[addresses.index(base)]

                for name, caller in ((DATA, ATTEST),):
                    start, leaf = address(caller), address(name)
                    text = read(start, obj.functions[caller].size)
                    sites = transfer(isa, preset, fork, name, caller, start, text, leaf, read)
                    profile = "lx" if prefix or accelerated else "scalar"
                    body = linked_body(target, preset, fork, name)
                    ac.require(body == linked_body(target, preset, "phase0", name),
                               f"{name}: fork-dependent instructions")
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
                        stem = "produce-copy-bits"
                        (directory / f"{stem}-{preset}-{profile}.bin").write_bytes(body)
                    entries.append(dict(name=name, fork=fork, profile=profile, address=leaf, bias=bias, calls=sites,
                                        body_sha256=hashlib.sha256(body).hexdigest()))
        for name in (DATA,):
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
