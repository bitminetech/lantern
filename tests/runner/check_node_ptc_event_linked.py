#!/usr/bin/env python3
"""Bind the PTC work selection, block resolution and byte transfer."""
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


ROOT = "lantern_node_ptc_event"
CALLERS = ("lantern_node_event",)


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


# Event tag and SSZ length guards, root lookup, block view, checked
# selection, then byte ID and post-state handoff to the work queue.
HANDOFF = {
    "x86_64": (
        "4883f812 0f8590000000 4983c418 49817c241092000000 756f 498b7c2408 498d7c3c08",
        "4883f8ff 745a 498b442410 4889442420 488b4250 4889442428 488b4258 4889442430 488d7c2420 488d742438",
        "4885c0 752a 48837c243800 7422 4c89e7", "4889c1 488b7c2438 488b742440 31d2 4531c0 4531c9"),
    "arm64": (
        "3f4900f1 81040054 b5620091 a90a40f9 3f4902f1 21030054 aa0640f9 aa020a8b 40210091",
        "1f0400b1 60020054 a90a40f9 e93300f9 2a2c45a9 eaaf06a9 e0830191 e1e30191",
        "600100b5 e93f40f9 290100b4 e00315aa", "e30300aa e08747a9 020080d2 040080d2 050080d2"),
    "riscv64": (
        "4943 63946208 e109 83b20901 13032009 63906206 03b38900 4e93 13058300",
        "fd52 63045504 83b20901 16e0 83b20505 16e4 83b28505 16e8 0a85 2c08",
        "1de1 e262 63810202 4e85", "aa86 6265 8275 0146 0147 8147"),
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
                size = slot.CALL_BYTES[isa]
                prior, before, after, args = map(bytes.fromhex, HANDOFF[isa])
                site = start + positions[0]
                resolve = site - len(before) - size
                put = site + size + len(after)
                submit = put + size + len(args)
                ac.require(resolve - len(prior) >= start and submit + size <= start + len(text),
                           f"{path}: truncated handoff in {caller}")
                for pc, seq in ((resolve - len(prior), prior), (site - len(before), before),
                                (site + size, after), (put + size, args)):
                    ac.require(read(pc, len(seq)) == seq, f"{path}: wrong {caller} handoff at {pc:#x}")
                for pc, callee in ((resolve, "find_block"), (put, "put"), (submit, "work")):
                    dest, _, _ = signed_call(isa, read, pc, int(isa == "x86_64"))
                    ac.require(dest == address("lantern_node_" + callee), f"{path}: wrong {callee}")
                dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                ac.require(dest == leaf, f"{path}: wrong transfer to {name}")
                sites.append(dict(caller=caller, entry=start, site=site, resume=site + size,
                                  block_site=resolve, put_site=put, work_site=submit,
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
