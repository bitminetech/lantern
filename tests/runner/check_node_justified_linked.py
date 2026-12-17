#!/usr/bin/env python3
"""Bind the justified checkpoint work selection and both submissions."""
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


ROOT = "lantern_node_justified"
CALLERS = ("lantern_node_head", "lantern_node_event")


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


# Pending check and checkpoint arguments, flags and state ID, checked work
# handoff with every unused field cleared, then the pending-bit publication.
HANDOFF = {
    "x86_64": (
        "48f7437002000000 7556 488b7d18 488d7520",
        "488b4b70 48894c2420 4889442428 488d7c2420 488d742430",
        "4885c0 7527 488b742438 4885f6 741d bf02000000 31d2 31c9 4531c0 4531c9",
        "488b442430 48894370"),
    "arm64": (
        "693a40f9 89020837 800e40f9 81820091", "693a40f9 e90306a9 e0830191 e1c30191",
        "600100b5 e13f40f9 210100b4 400080d2 020080d2 030080d2 040080d2 050080d2",
        "e93b40f9 693a00f9"),
    "riscv64": (
        "83b20407 93f22200 63930204 03358901 93050902", "83b20407 16e0 2ae4 0a85 0c08",
        "19ed e265 89cd 0945 0146 8146 0147 8147", "c262 23b85406"),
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
                prior, before, after, commit = map(bytes.fromhex, HANDOFF[isa])
                site = start + positions[0]
                resolve = site - len(before) - size
                submit = site + size + len(after)
                ac.require(resolve - len(prior) >= start and submit + size + len(commit) <= start + len(text),
                           f"{path}: truncated handoff in {caller}")
                for pc, seq in ((resolve - len(prior), prior), (site - len(before), before),
                                (site + size, after), (submit + size, commit)):
                    ac.require(read(pc, len(seq)) == seq, f"{path}: wrong {caller} handoff at {pc:#x}")
                for pc, callee in ((resolve, "checkpoint_state"), (submit, "work")):
                    dest, _, _ = signed_call(isa, read, pc, int(isa == "x86_64"))
                    ac.require(dest == address("lantern_node_" + callee), f"{path}: wrong {callee}")
                dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                ac.require(dest == leaf, f"{path}: wrong transfer to {name}")
                sites.append(dict(caller=caller, entry=start, site=site, resume=site + size,
                                  checkpoint_site=resolve, work_site=submit,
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
