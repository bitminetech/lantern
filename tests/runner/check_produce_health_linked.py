#!/usr/bin/env python3
"""Bind the producer's historical scan and builder health checks across all forks."""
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


HEALTH = "lantern_produce_health"
# Between the proposer lookup and health check the caller restores scratch
# before Fulu, checks the result, scans the root ring and builds the view.
# Each entry pins the length, SHA-256 of that entire span and status guard.
SETUP = {
    "x86_64-mainnet": (
        (192, "f856479289feb6dc8e363f3353c248f424ef11e0f0ab0d0f03cdab56119637a3", "4885c00f85c2000000"),
        (188, "7fb10a81a3c4cadf3b085870a55a16888650c18be7b20475e677a70d77c06c99", "4885c00f85c2000000"),
    ),
    "x86_64-minimal": (
        (186, "ad5df7f750502fd1cd445ea52d0eb9324683a3810ffc2aefc1e0773a85d100c4", "4885c00f85c2000000"),
        (182, "2f299dad2f328852adb9544d7e62f78f42e97d4a46d64890d174ec0da54ebdad", "4885c00f85c2000000"),
    ),
    "arm64-mainnet": (
        (172, "18c68a8e747865a2c2e877f5cadecc7f4cc249438d674e89168464553ec41467", "400600b5"),
        (168, "dca8145da4afbf37aca24873943c349b669017bcfa8a624309c0372b86cec7ac", "400600b5"),
    ),
    "arm64-minimal": (
        (164, "bb816e28250a0da0ffe85e473ef3c6ce34d4419798860f5f40d4fbc972ac66eb", "c00500b5"),
        (160, "d7c7248bdbd4d9ccada33c45be0b824e204be5250d3a05efad31c1e590f32e83", "c00500b5"),
    ),
    "riscv64-mainnet": (
        (156, "519f99384faf852ee6206e0a7facf43c5f4425bf6cf24a4adf4f755999a7ec5d", "4de18332"),
        (152, "340cde5e76787b72f20f47a8e541e72c9b7bf77b9de3ebec173f325de19338a2", "4de18332"),
    ),
    "riscv64-minimal": (
        (152, "91a4e169fb1e782d1f77b3627baa02be32a5ddfadd6ef79793e0d62835d99fce", "59ed8332"),
        (148, "59091b76d0ed806f2519dbf005f1029ae41d4f4962e8f603278788aefa0a6efb", "59ed8332"),
    ),
}


@cache
def linked_body(target, preset, fork, name):
    body, relocs = function_image(target, preset, fork, name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(body)
    return body


def transfer(isa, preset, fork, caller, start, text, leaf, read, proposer):
    width, digest, status = SETUP[f"{isa}-{preset}"][int(fork in ("fulu", "gloas"))]
    positions = slot.decoded_calls(isa, text, start, leaf)
    ac.require(len(positions) == 1, f"{fork}/{caller}: expected one call, got {len(positions)}")
    size = slot.CALL_BYTES[isa]
    off = next(iter(positions))
    site = start + off
    resume = site + size
    guard = bytes.fromhex(status)
    ac.require(off >= width + size and resume + len(guard) <= start + len(text),
               f"{fork}/{caller}: call outside producer")
    prev = site - width - size
    ac.require(hashlib.sha256(text[off-width:off]).hexdigest() == digest and
               read(resume, len(guard)) == guard, f"{fork}/{caller}: wrong projection or status guard")
    for pc, target in ((prev, proposer), (site, leaf)):
        dest, disp, operand = signed_call(isa, read, pc, int(isa == "x86_64"))
        ac.require(dest == target, f"{fork}/{caller}: wrong transfer at {pc:#x}")
    return [dict(caller=caller, entry=start, site=site, resume=resume, proposer=prev,
                 displacement=disp, operand=operand.hex())]


def anchor(fork):
    return f"lantern_{fork}_node_produce_block"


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

                name = HEALTH
                leaf = address(name)
                caller = f"lantern_{fork}_node_produce_check"
                start = named(prefix + caller)
                text = read(start, obj.functions[caller].size)
                proposer = named(prefix + f"lantern_{fork}_get_beacon_proposer_index")
                sites = transfer(isa, preset, fork, caller, start, text, leaf, read, proposer)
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
                    stem = "produce-health"
                    (directory / f"{stem}-{preset}-{profile}.bin").write_bytes(body)
                entries.append(dict(name=name, fork=fork, profile=profile, address=leaf, bias=bias, calls=sites,
                                    body_sha256=hashlib.sha256(body).hexdigest()))
        for name in (HEALTH,):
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
