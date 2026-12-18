#!/usr/bin/env python3
"""Bind the proposer cache view, hit, eviction and private copy paths."""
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


ROOT = "lantern_node_gossip_state"
CALLERS = ("lantern_node_message_run",)


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


# Complete caller spans between the second fork lookup and the justified root lookup.
HANDOFF = {
    "x86_64": (
        "4885c0740948c744245800000000488b442458488b7c2450483b4424180f8568010000488dbb80170000498b453048334728"
        "498b4d3848334f084809c8498b4d4048334f104809c8498b4d4848334f184809c8498b4d5048334f204809c8488944242048"
        "8b074889442428488b47304889442440498b453048334760498b4d3848334f404809c8498b4d4048334f484809c8498b4d48"
        "48334f504809c8498b4d5048334f584809c84889442430488b47384889442438488b47684889442448488d7c2420488d7424"
        "50",
        "4885c00f85b4000000488d9380170000488b4424504885c07417483b0274044883c23848ff42304889442408e98c00000048"
        "8b4424584883f8027420486bc0384801c24889542418488b324885f6740cbf0300000031d2",
        "",
        "48894424084889c2488b742410bf02000000",
        "48837c245802743d488b542418488b442408488902498b453848894208498b454048894210498b454848894218498b455048"
        "894220498b45304889422848c742300100000048c744241000000000488d7d20",
    ),
    "arm64": (
        "400000b4ff4f00f9e04f40f9e25340f91f001ceb210c005410f082d27c02108bc91a40f98a1740f929010acacb1e40f98a07"
        "40f96b010aca29010baacb2240f98a0b40f96b010aca29010baacb2640f98a0f40f96b010aca29010baacb2a40f98a1340f9"
        "6b010aca29010baae93300f9890340f9e93700f9891b40f9e94300f9c91a40f98a3340f929010acacb1e40f98a2340f96b01"
        "0aca29010baacb2240f98a2740f96b010aca29010baacb2640f98a2b40f96b010aca29010baacb2a40f98a2f40f96b010aca"
        "29010baae93b00f9891f40f9e93f00f9893740f9e94700f9e0830191e1430291",
        "600500b5fa4b40f93a0100b4890340f93f011aeb400000549ce30091891b40f929050091891b00f921000014e94f40f93f09"
        "00f1000100540a0780d23c710a9b810340f9810000b4600080d2020080d2",
        "",
        "fa0300aae20300aa400080d2e1031baa",
        "e94f40f93f0900f1c00100549a0300f9c91e40f9890700f9c92240f9890b00f9c92640f9890f00f9c92a40f9891300f9c91a"
        "40f9891700f9290080d2891b00f91b0080d280820091",
    ),
    "riscv64": (
        "11c102fc627506666312a517856893880878338d140183320a0303338d02b3c2620083338a0303338d00b3c36300b3e27200"
        "83330a0403330d01b3c36300b3e2720083338a0403338d01b3c36300b3e2720083330a0503330d02b3c36300b3e2720016e0"
        "83320d0016e483320d0316f083320a0303330d06b3c2620083338a0303330d04b3c36300b3e2720083330a0403338d04b3c3"
        "6300b3e2720083338a0403330d05b3c36300b3e2720083330a0503338d05b3c36300b3e2720016e883328d0316ec83328d06"
        "16f40a850c18",
        "59e9427c630e0c0083320d0063848201130d8d0383320d03850223385d02a5a8e27209436380620213038003b3826202169d"
        "83350d0099c50d450146",
        "",
        "2a8c2a860945e685",
        "e2720943638b620223308d0183328a0323345d0083320a0423385d0083328a04233c5d0083320a0523305d0283320a032334"
        "5d02854223385d02814c13050902",
    ),
}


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
                site = start + next(iter(positions))
                size = slot.CALL_BYTES[isa]
                prepare, choose, released, allocate, install = map(bytes.fromhex, HANDOFF[isa])
                fork = site - len(prepare) - size
                free = site + size + len(choose)
                fresh = free + size + len(released)
                copy = fresh + size + len(allocate)
                justified = copy + size + len(install)
                ac.require(start <= fork and justified + size <= start + len(text),
                           f"{path}: selection outside caller")
                for location, expected in ((fork, prepare), (site, choose), (free, released),
                                           (fresh, allocate), (copy, install)):
                    ac.require(not expected or read(location + size, len(expected)) == expected,
                               f"{path}: wrong cache sequence following {location:#x}")
                for pc, callee in ((fork, "lantern_node_fork"), (free, "lantern_node_ids"),
                                   (fresh, "lantern_node_new_id"), (copy, "lantern_node_ids"),
                                   (justified, "lantern_node_find_block"), (site, name)):
                    dest, disp, operand = signed_call(isa, read, pc, int(isa == "x86_64"))
                    ac.require(dest == address(callee), f"{path}: wrong transfer to {callee}")
                sites.append(dict(caller=caller, entry=start, site=site, resume=site + size,
                                  fork=fork, release=free, fresh=fresh, copy=copy, justified=justified,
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
