#!/usr/bin/env python3
"""Bind the block retention calculation, fork dispatch and three callers."""
import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
import check_node_store_slot_linked as slot
from check_node_fork_linked import fork_caller_abi
from check_get_seed_linked import function_image, profiles, signed_call
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses


ROOT = "lantern_node_serve_slot"
CALLERS = ("lantern_node_backfill_link", "lantern_node_backfill_ask", "lantern_node_request")


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


FORKS = ("phase0", "altair", "bellatrix", "capella", "deneb", "electra", "fulu", "gloas")


def sequence(isa, text, caller):
    # Interleave exact instruction bytes and symbolic call destinations.
    wrap = {"x86_64": slot.x86_wrapper, "arm64": slot.arm_wrapper, "riscv64": slot.rv_wrapper}[isa]
    _, query, before, after, _ = wrap(text, caller)
    _, schedule, save, restore = fork_caller_abi(isa, text, caller)
    ac.require(schedule == query + 48, f"{caller}: lookback scratch overlaps fork arguments")
    call = slot.CALL_BYTES[isa]
    dispatch = []
    if isa == "x86_64":
        config = bytes.fromhex("4889c7 488db3d8020000")
        ptr = lambda i: slot.x86_stack(0x8d, (7, 6, 2)[i], query + 8*i)
        setup = bytes.fromhex("4989c2 488dbbd8020000") + ptr(1)
        for n in range(1, 8):
            dispatch += [bytes.fromhex("4983fa") + bytes([n, 0x73, 7]), FORKS[n-1],
                         bytes([0xeb, (7-n)*13 + call])]
        fallback = slot.x86_stack(0xc7, 0, query + 8) + bytes.fromhex("ffffffff")
        guard = bytes.fromhex("4885c074") + bytes([len(fallback)]) + fallback
        load = slot.x86_stack(0x8b, 0, query + 16)
        result = bytes.fromhex("4885c075") + bytes([len(load)+2]) + load + bytes.fromhex("eb02 31c0")
    elif isa == "arm64":
        config = bytes.fromhex("61620b91")
        ptr = lambda i: slot.u32(0x910003e0 | i | ((query + 8*i) << 10))
        setup = bytes.fromhex("ef0300aa 60620b91") + ptr(1)
        for n in range(1, 8):
            dispatch += [slot.u32(0xf10001ff | (n << 10)) + slot.u32(0x54000062), FORKS[n-1],
                         slot.u32(0x14000002 + (7-n)*4)]
        guard = bytes.fromhex("600000b4 09008092") + slot.arm_stack(0xf9000000, 9, query + 8)
        result = slot.u32(0xb5000060) + slot.arm_stack(0xf9400000, 0, query + 16)
        result += bytes.fromhex("02000014 000080d2")
    else:
        config = bytes.fromhex("9385842d")
        ptr = lambda i: slot.rv_stack_address(query + 8*i, 10 + i)
        setup = bytes.fromhex("aa8f 1385842d") + ptr(1)
        for n, jump in enumerate(("ada0", "a9a8", "a9a0", "2da8", "2da0", "29a8", "29a0"), 1):
            dispatch += [slot.u16(0x4f01 | n << 2) + bytes.fromhex("63f7ef01"), FORKS[n-1],
                         bytes.fromhex(jump)]
        guard = bytes.fromhex("19c1 fd52") + slot.rv_store(5, query + 8)
        result = bytes.fromhex("19e1") + slot.rv_load(10, query + 16) + bytes.fromhex("11a0 0145")
    return [before, "lantern_node_store_slot", after + config + save, "lantern_node_fork",
            restore + setup, *dispatch, FORKS[-1], guard + ptr(0) + ptr(1) + ptr(2)], result, query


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
            member = "common"
            obj = get_object(directory, preset, "", member, os_name, isa)
            name = ROOT
            anchor = slot.ANCHOR

            def address(symbol):
                if isa == "riscv64":
                    return named(symbol)
                return named(prefix + anchor) + obj.functions[symbol].offset - obj.functions[anchor].offset

            leaf = address(name)
            sites = []
            for caller in CALLERS:
                start = address(caller)
                text = read(start, obj.functions[caller].size)
                positions = slot.decoded_calls(isa, text, start, leaf)
                ac.require(len(positions) == 1, f"{path}: wrong {caller} sites {positions}")
                size = slot.CALL_BYTES[isa]
                parts, result, query = sequence(isa, text, caller)
                site = start + positions[0]
                cursor = site - sum(len(p) if isinstance(p, bytes) else size for p in parts)
                ac.require(cursor >= start and site + size + len(result) <= start + len(text),
                           f"{path}: {caller} sequence outside caller")
                transfers = []
                for p in parts:
                    if isinstance(p, bytes):
                        actual = read(cursor, len(p))
                        ac.require(actual == p, f"{path}: {caller} at {cursor:#x}: {actual.hex()} != {p.hex()}")
                        cursor += len(p)
                    else:
                        dest, _, _ = signed_call(isa, read, cursor, int(isa == "x86_64"))
                        expected = (named(f"{prefix}lantern_{p}_compute_min_epochs_for_block_requests")
                                    if p in FORKS else address(p))
                        ac.require(dest == expected, f"{path}: {caller} wrong transfer to {p}")
                        transfers.append(dict(site=cursor, destination=dest, callee=p))
                        cursor += size
                dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                ac.require(cursor == site and dest == leaf and read(site + size, len(result)) == result,
                           f"{path}: {caller} wrong serving slot call or return")
                sites.append(dict(caller=caller, entry=start, site=site, resume=site + size,
                                  query_offset=query, output_offset=query + 16, sources=transfers,
                                  displacement=disp, operand=operand.hex()))
            body = image(target, preset, name)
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
