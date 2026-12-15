#!/usr/bin/env python3
"""Bind reward lookup to the participant and proposer calls from Altair onward."""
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

DATA = "lantern_node_reward_entry"
REWARDS = "lantern_node_sync_rewards"

# Argument setup, length of the status check and ordinal-to-row conversion.
SETUP = {
    "x86_64": ("48894c2460488b4c243048894c24684c89ff488d742458488d4c2470", 9,
               "488b4c247848894c2430488b442470488d0440498d04c7"),
    "arm64": ("6202028be0ab07a9f94700f9e00318aae1e30191e3430291", 4,
              "e93b40f9e06749a90004008b000f008b"),
    "riscv64": ("269616f05ef45a852c081418", 4, "e27b42759312150016950e055a95"),
}


@cache
def linked_body(target, preset, fork, name):
    body, relocs = function_image(target, preset, fork, name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return body
    jumps = [(8, 30), (20, 54), (38, 86), (50, 4), (82, 90)]
    expected = [(i, f".local+{to:#x}", "R_RISCV_BRANCH")
                for i, to in jumps]
    ac.require(relocs == expected, f"{name}: unexpected local branch targets")
    code = bytearray(body)
    for (i, _, kind), (_, to) in zip(relocs, jumps):
        patch_local(code, i, kind, to)
    ac.check_riscv_instruction_boundaries(code)
    return bytes(code)


def transfer(isa, fork, name, caller, start, text, leaf, read):
    setup, skip, result = SETUP[isa]
    before, after = bytes.fromhex(setup), bytes.fromhex(result)
    positions = slot.decoded_calls(isa, text, start, leaf)
    expected = 2
    ac.require(len(positions) == expected, f"{fork}/{name}: wrong call count")
    sites = []
    for off in positions:
        site = start + off
        resume = site + slot.CALL_BYTES[isa]
        dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
        ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                   f"{name}: wrong transfer")
        check = read(resume, skip)
        op = int.from_bytes(check, "little")
        if isa == "x86_64":
            ok = check.startswith(bytes.fromhex("4885c00f85"))
        elif isa == "arm64":
            ok = op & 0xff00001f == 0xb5000000
        else:
            if op & 3 == 1:
                skip = 2
                ok = op & 0xe383 == 0xe101  # c.bnez a0
            else:
                ok = op & 0x01fff07f == 0x51063
        ac.require(ok and off >= len(before) and text[off-len(before):off] == before and
                   resume + skip + len(after) <= start + len(text) and
                   read(resume + skip, len(after)) == after,
                   f"{name}: argument or result mismatch at {site:#x}")
        sites.append(dict(caller=caller, entry=start, site=site, resume=resume,
                          displacement=disp, operand=operand.hex()))
    return sites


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

                for name, caller in ((DATA, REWARDS),):
                    start, leaf = address(caller), address(name)
                    text = read(start, obj.functions[caller].size)
                    sites = transfer(isa, fork, name, caller, start, text, leaf, read)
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
                        stem = "node-reward-entry"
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
