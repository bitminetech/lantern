#!/usr/bin/env python3
"""Check both reward callers, their ordered input lookups and all linked sync calculations."""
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

DATA = "lantern_node_sync_values"
REWARDS = "lantern_node_sync_rewards"

BLOCK = "lantern_node_block_rewards"

# Setup of the total balance, per-increment and sync calls, then both output loads.
SETUP = {
    ("x86_64", BLOCK): ("4889df4c89ee488d9424e0000000", "4889df4c89ee488d9424e8000000",
                        "488dbc24e0000000488db424f0000000", "488b9424f0000000488b8c24f8000000"),
    ("x86_64", REWARDS): ("4889df4c89ee488d942480000000", "4889df4c89ee488d942488000000",
                          "488dbc2480000000488db42490000000", "488b942490000000488b8c2498000000"),
    ("arm64", BLOCK): ("e00313aae10316aae2830491", "e00313aae10316aae2a30491",
                       "e0830491e1c30491", "e10b53a9"),
    ("arm64", REWARDS): ("e00313aae10316aae2830291", "e00313aae10316aae2a30291",
                         "e0830291e1c30291", "e10b4ba9"),
    ("riscv64", BLOCK): ("2685d2851019", "2685d2853019", "08198c01", "8e652e66"),
    ("riscv64", REWARDS): ("2685d2859000", "2685d285b000", "88008c08", "c6656666"),
}


@cache
def linked_body(target, preset, fork, name):
    body, relocs = function_image(target, preset, fork, name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(body)
    return body


def failure_pc(isa, pc, read):
    if isa == "x86_64":
        check = read(pc, 9)
        ac.require(check[:5] == bytes.fromhex("4885c00f85"), "expected test status and jnz")
        return pc + 9 + int.from_bytes(check[5:], "little", signed=True)
    op = int.from_bytes(read(pc, 4), "little")
    if isa == "arm64":
        ac.require(op & 0xff00001f == 0xb5000000, "expected cbnz x0")
        distance = ((op >> 5) & 0x7ffff) << 2
        return pc + (distance ^ 0x100000) - 0x100000
    ac.require(op & 0x01fff07f == 0x51063, "expected bne a0, zero")
    distance = ((op >> 31) << 12 | ((op >> 7) & 1) << 11 |
                ((op >> 25) & 63) << 5 | ((op >> 8) & 15) << 1)
    return pc + (distance ^ 4096) - 4096


def transfer(isa, fork, caller, start, text, leaf, lookups, read):
    before, second, args, result = map(bytes.fromhex, SETUP[isa, caller])
    positions = slot.decoded_calls(isa, text, start, leaf)
    ac.require(len(positions) == 1, f"{fork}/{caller}: wrong sync call count")
    off, = positions
    size = slot.CALL_BYTES[isa]
    check = 9 if isa == "x86_64" else 4
    site = start + off
    rate = site - len(args) - check - size
    total = rate - len(second) - check - size
    resume = site + size
    ac.require(start <= total - len(before) and resume + check + len(result) <= start + len(text),
               f"{caller}: truncated sync calculation")
    targets = []
    for addr, setup, expected in zip((total, rate, site), (before, second, args), (*lookups, leaf)):
        dest, disp, operand = signed_call(isa, read, addr, int(isa == "x86_64"))
        ac.require(dest == expected and (isa != "riscv64" or dest % 2 == 0),
                   f"{fork}/{caller}: wrong reward transfer at {addr:#x}")
        ac.require(read(addr-len(setup), len(setup)) == setup, f"{caller}: wrong argument setup")
        targets.append(failure_pc(isa, addr + size, read))
    ac.require(len(set(targets)) == 1 and resume + check + len(result) <= targets[0] < start + len(text),
               f"{caller}: failure bypasses cleanup or reads an output")
    ac.require(read(resume + check, len(result)) == result, f"{caller}: missing result loads")
    return dict(caller=caller, entry=start, site=site, resume=resume, displacement=disp,
                operand=operand.hex(), total_site=total, increment_site=rate, failure=targets[0])


def anchor(fork):
    return f"lantern_{fork}_node_sync_rewards"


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
            forks = [f for f in ac.FORKS if f != "phase0"]
            addresses = sorted(named(prefix + anchor(f)) for f in forks)
            for fork in forks:
                key = anchor(fork)
                base = named(prefix + key)
                obj = get_object(directory, preset, "", fork, os_name, isa)

                def address(sym):
                    if sym in (key, REWARDS):
                        return base
                    if isa != "riscv64":
                        return base + obj.functions[sym].offset - obj.functions[key].offset
                    # RISC-V relaxation moves individual local labels. Pair
                    # each occurrence with the reward calculation in the same fork.
                    values = sorted(syms.get(sym, ()))
                    ac.require(len(values) == len(addresses), f"{path}: {sym} multiplicity")
                    return values[addresses.index(base)]

                name = DATA
                leaf = address(name)
                sites = []
                lookups = [named(prefix + f"lantern_{fork}_{fn}") for fn in
                           ("get_total_active_balance", "get_base_reward_per_increment")]
                for caller in (BLOCK, REWARDS):
                    start = named(prefix + caller.replace("lantern_", f"lantern_{fork}_"))
                    text = read(start, obj.functions[caller].size)
                    sites.append(transfer(isa, fork, caller, start, text, leaf, lookups, read))
                profile = "lx" if prefix or accelerated else "scalar"
                body = linked_body(target, preset, fork, name)
                ac.require(body == linked_body(target, preset, "altair", name),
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
                    stem = "node-sync-values"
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
