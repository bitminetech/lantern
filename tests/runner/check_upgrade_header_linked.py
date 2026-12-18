#!/usr/bin/env python3
"""Bind payload header layout, PartRef gathering and both upgrade transfers."""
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

COUNT = "lantern_upgrade_header"
FORKS = ("capella", "deneb")

# From formation of the new part address through the padded stack copy.
# Check the first bytes after the return as well, separately by destination.
SETUP = {
    ("x86_64", "mainnet"): (
        "4b8d3c3e4901cf4889fa488b8360c22900488bbb58c229004801df488b8fc8010000488b"
        "b7c00100004801fe4989f8488d7c244048c7070000000048c747080000000048c7471000"
        "00000048c7471800000000f3a44c89c7488d742440",
        {"capella": "31c0", "deneb": "488b"}),
    ("x86_64", "minimal"): (
        "4b8d3c3e4901cf4889fa488b8360280000488bbb582800004801df488b8fc8010000488b"
        "b7c00100004801fe4989f8488d7c244048c7070000000048c747080000000048c7471000"
        "00000048c7471800000000f3a44c89c7488d742440",
        {"capella": "31c0", "deneb": "488b"}),
    ("arm64", "mainnet"): (
        "e002188b1803098be20300aa104b98d23005a0f2606a70f8104c98d23005a0f26b6a70f8"
        "6002008b09e040f90ae440f90900098be10302913f7c00a93f7c01a90b0080d27f010aeb"
        "a20000542c696b382c682b386b050091fbffff17",
        {"capella": "0a0080d2", "deneb": "105098d2"}),
    ("arm64", "minimal"): (
        "e002188b1803098be20300aa602e54f96b3254f96002008b09e040f90ae440f90900098b"
        "e10302913f7c00a93f7c01a90b0080d27f010aeba20000542c696b382c682b386b050091"
        "fbffff17",
        {"capella": "0a0080d2", "deneb": "6a4254f9"}),
    ("riscv64", "mainnet"): (
        "33856a011a9b2a86b7c8290093880826a69803b30800b7c8290093888825a69803b50800"
        "26958333851c0333051c2a930c1023b0050023b4050023b8050023bc05002e8e638a0300"
        "834e03002300de010503050efd13fdb7",
        {"capella": "8142", "deneb": "b7c8"}),
    ("riscv64", "minimal"): (
        "33856a011a9b2a868d6893880886a69803b308008d6893888885a69803b5080026958333"
        "851c0333051c2a930c1023b0050023b4050023b8050023bc05002e8e638a0300834e0300"
        "2300de010503050efd13fdb7",
        {"capella": "8142", "deneb": "8d68"}),
}


def linked_body(target, preset, fork, name):
    body, relocs = function_image(target, preset, fork, name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(body)
    return body


def transfer(isa, preset, fork, name, start, text, leaf, read):
    setup, resumes = SETUP[isa, preset]
    before, after = bytes.fromhex(setup), bytes.fromhex(resumes[fork])
    positions = slot.decoded_calls(isa, text, start, leaf)
    ac.require(len(positions) == 1, f"{name}: expected one direct call")
    off, = positions
    ac.require(off >= len(before) and text[off - len(before):off] == before,
               f"{name}: incorrect input address sequence")
    site = start + off
    resume = site + slot.CALL_BYTES[isa]
    ac.require(read(resume, len(after)) == after, f"{name}: changed continuation")
    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
    ac.require(dest == leaf and resume + 4 <= start + len(text), f"{name}: incorrect transfer")
    if isa == "riscv64":
        ac.require((site + disp) % 2 == 0, "odd JALR address")
    return dict(caller=name, entry=start, site=site, resume=resume,
                displacement=disp, operand=operand.hex())


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    os_name, isa = target.split("-")
    reports = []
    for path, preset, accelerated in profiles(directory, target):
        app = path.name.startswith("lantern-")
        if not (app or all_binaries):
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
            forks = [f for f in FORKS if prefix + f"lantern_{f}_upgrade_to_{f}" in syms]
            expected = FORKS
            ac.require(set(expected) <= set(forks), f"{path}: missing upgrade entry")
            leaves = sorted(syms.get(COUNT, ()))
            if isa == "riscv64":
                ac.require(len(leaves) == len(forks), f"{path}: wrong number of headers")
            for index, fork in enumerate(forks):
                obj = archive_object(directory, preset, "", fork, os_name, isa)
                caller = f"lantern_{fork}_upgrade_to_{fork}"
                start = named(prefix + caller)
                leaf = (leaves[index] if isa == "riscv64" else
                        start + obj.functions[COUNT].offset - obj.functions[caller].offset)
                text = read(start, obj.functions[caller].size)
                sites = [transfer(isa, preset, fork, caller, start, text, leaf, read)]
                name = COUNT
                profile = "lx" if prefix or accelerated else "scalar"
                body = linked_body(target, preset, fork, name)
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
                    stem = "upgrade-header"
                    (directory / f"{stem}-{preset}-{profile}-{fork}.bin").write_bytes(body)
                entries.append(dict(name=name, fork=fork, profile=profile, address=leaf, bias=bias, calls=sites,
                                    body_sha256=hashlib.sha256(body).hexdigest()))
        if COUNT in syms:
            ac.require({x["address"] for x in entries} == syms[COUNT], f"{path}: unbound {COUNT}")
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
