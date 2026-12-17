#!/usr/bin/env python3
"""Check each matching target body and direct call at its linked address."""
import argparse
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

from check_node_pending_linked import link_local_branches
from functools import cache
import struct

TARGET = "lantern_get_matching_target_attestations"
FORKS = ac.FORKS[:1]
FIXED = {"mainnet": 0x2901e8, "minimal": 0x1be8}


def check_adapter(isa, caller, site, index, name, fork, path):
    nxt = site + slot.CALL_BYTES[isa]
    # The head-filter caller saves its three incoming arguments in place.
    # The delta routines use the stack epoch. Node hooks use saved pointers.
    if name == "get_matching_head_attestations":
        args = ("4889fb4989f44889d5", "f30300aaf40301aaf50302aa", "aa84ae893289")
    elif name == "process_justification_and_finalization" and index == 0:
        args = ("4889df488d7424284c89f2", "e00313aae1a30191e20317aa", "26852c005686")
    elif name in ("get_target_deltas", "get_inactivity_penalty_deltas",
                  "process_justification_and_finalization"):
        args = ("4889df488d7424204c89f2", "e00313aae1830191e20317aa", "26858a855686")
    elif name == "node_attestation_rewards":
        args = ("4889df4c89e6488b542408", "e00313aae10315aae2031aaa", "2685ce856286")
    elif name == "node_reward_totals" and index == 1:
        args = ("4889df488d742420488b542408", "e00313aae1030aaae2031aaa", "2685f2856286")
    elif name == "node_reward_totals":
        args = ("4889df498d7500488b542408", "e00313aae10316aae2031aaa", "2685d2856286")
    else:
        raise ValueError(name)
    pre = bytes.fromhex(args[("x86_64", "arm64", "riscv64").index(isa)])
    ac.require(site >= len(pre) and caller[site-len(pre):site] == pre,
               f"{path}: wrong state, epoch or output argument in {name}")
    # Justification branches to the success path on zero and compares
    # the failure code against the short-room status on fallthrough.
    if name == "process_justification_and_finalization":
        if isa == "x86_64":
            ac.require(caller[nxt:nxt+4] == bytes.fromhex("4885c074") and
                       caller[nxt+5:nxt+9] == bytes.fromhex("4883f801"), f"{path}: expected test and cmp")
            error = nxt + 5 + struct.unpack_from("<b", caller, nxt+4)[0]
        elif isa == "arm64":
            ac.require(caller[nxt:nxt+8] == bytes.fromhex("a00000b41f0400f1"), f"{path}: expected cbz and cmp")
            error = nxt + 20
        else:
            ac.require(caller[nxt:nxt+4] == bytes.fromhex("19c58548"), f"{path}: expected c.beqz and li")
            error = nxt + 14
    elif isa == "x86_64" and caller[nxt:nxt+4] == bytes.fromhex("4885c075"):
        error = nxt + 5 + struct.unpack_from("<b", caller, nxt+4)[0]
    elif isa == "x86_64":
        ac.require(caller[nxt:nxt+5] == bytes.fromhex("4885c00f85"), f"{path}: missing status test")
        error = nxt + 9 + struct.unpack_from("<i", caller, nxt+5)[0]
    elif isa == "arm64":
        word, = struct.unpack_from("<I", caller, nxt)
        ac.require(word & 0xff00001f == 0xb5000000, f"{path}: expected CBNZ x0")
        error = nxt + 4 * ((word >> 5) & 0x7ffff)
    else:
        word, = struct.unpack_from("<I", caller, nxt)
        if word & 3 == 3:
            ac.require(word & 0x01fff07f == 0x51063, f"{path}: expected BNEZ a0")
            delta = (word >> 31 << 12) | ((word >> 7 & 1) << 11) | ((word >> 25 & 63) << 5) | ((word >> 8 & 15) << 1)
        else:
            ac.require(word & 0xe383 == 0xe101, f"{path}: expected C.BNEZ a0")
            delta = ((word >> 12 & 1) << 8) | ((word >> 5 & 3) << 6) | ((word >> 2 & 1) << 5)
            delta |= ((word >> 10 & 3) << 3) | ((word >> 3 & 3) << 1)
        error = nxt + delta
    ac.require(nxt < error < len(caller), f"{path}: invalid status branch in {name}")


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    os_name, isa = target.split("-")
    reports = []
    objects = cache(archive_object)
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
        for prefix in (("", "lx_") if app and isa != "riscv64" else (("lx_" if accelerated else ""),)):
            profile = "lx" if prefix else "scalar"
            blob = bytearray()
            for index, fork in enumerate(FORKS):
                stem = (prefix if app else "") + "lantern_" + fork + "_"
                obj = objects(directory, preset, prefix, fork, os_name, isa)
                leaf = named(stem + "get_matching_target_attestations")
                expected, relocs = function_image(target, preset, fork, TARGET)
                ac.require(isa == "riscv64" or not relocs, f"{path}: unexpected relocation")
                body = link_local_branches(expected, relocs)
                if isa == "riscv64":
                    ac.check_riscv_instruction_boundaries(body)
                code = read(leaf, len(body))
                ac.require(code[:len(body)] == body, f"{path}: {stem}get_matching_target_attestations bytes")
                ac.require(isa == "x86_64" or leaf % 4 == 0, f"{path}: code alignment")
                ac.require(isa != "x86_64" or 0 < leaf < 2**47 - len(code), f"{path}: noncanonical PC")
                bias = 0x80000000 if isa == "riscv64" and leaf < 0x80000000 else 0
                if isa == "riscv64":
                    ac.require(0x80000000 <= leaf+bias <= 0x100000000-len(code), f"{path}: Sail RAM")
                calls = []
                callers = ["get_matching_head_attestations", "get_target_deltas",
                           "get_inactivity_penalty_deltas", "process_justification_and_finalization",
                           "node_reward_totals", "node_attestation_rewards"]
                for name in callers:
                    fn = obj.functions["lantern_" + name]
                    start = named(stem + name)
                    ac.require(isa == "riscv64" or start - leaf == fn.offset - obj.functions[TARGET].offset,
                               f"{path}: caller placement {stem}{name}")
                    caller = read(start, fn.size)
                    sites = slot.decoded_calls(isa, caller, start, leaf)
                    multiple = name in ("node_reward_totals", "process_justification_and_finalization")
                    ac.require(len(sites) == 1 + int(multiple), f"{path}: {stem}{name} calls at {sites}")
                    for index, offset in enumerate(sites):
                        check_adapter(isa, caller, offset, index, name, fork, path)
                        site = start + offset
                        dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                        ac.require(dest == leaf and (isa != "riscv64" or (site+disp) % 2 == 0),
                                   f"{path}: wrong matching target target")
                        calls.append(dict(caller=stem + name, entry=start, site=site, target=dest,
                                          resume=site+slot.CALL_BYTES[isa], displacement=disp,
                                          operand=operand.hex(), caller_sha256=hashlib.sha256(caller).hexdigest()))
                entries.append(dict(name=TARGET, fork=fork, profile=profile, address=leaf, bias=bias,
                                    calls=calls, code_bytes=len(body), fetch_bytes=len(code),
                                    body_sha256=hashlib.sha256(code).hexdigest()))
                if bodies and app:
                    ref = 0x290158 if preset == "mainnet" else 0x1b58
                    blob += struct.pack("<QQQ", FIXED[preset], ref, len(code)) + code
            if bodies and app:
                (directory / f"get-matching-target-attestations-{preset}-{profile}.bin").write_bytes(blob)
        for name in (TARGET,):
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
