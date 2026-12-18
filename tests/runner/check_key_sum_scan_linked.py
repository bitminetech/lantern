#!/usr/bin/env python3
"""Bind all committee key checks, the cache fill and the first point addition."""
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


SCAN = "lantern_key_sum_scan"
# Three scans, cache fill and first addition in the KeySum constructor.
# Pin entry through the final scan guard, checking each call separately.
SETUP = {
    "x86_64": (120, 310, 425, 525, 849, 586,
        "d79d7f384c61b2a04b15b88399edf44ba4cb766756dc8796cf0468ae4cea87bb"),
    "arm64": (132, 324, 436, 520, 752, 588,
        "d3ab8452abcb69be50f403138dcc057cb7cfa37c6252bf4696cdb2d227cb81f7"),
    "riscv64": (116, 266, 348, 426, 662, 472,
        "d324bbc4fcbc308466e107a407a255c159b68f1b6522de5b6a967672727dbac9"),
}


@cache
def linked_body(target, preset, fork, name):
    body, relocs = function_image(target, preset, fork, name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(body)
    return body


def transfer(isa, caller, start, text, leaf, read, verify, plus):
    a, b, fill, c, add, end, digest = SETUP[isa]
    size = slot.CALL_BYTES[isa]
    sites = []
    positions = slot.decoded_calls(isa, text, start, leaf)
    ac.require(sorted(positions) == [a, b, c] and add + size <= len(text),
               f"{caller}: wrong scan locations {positions}")
    spans = (text[:a], text[a+size:b], text[b+size:fill], text[fill+size:c], text[c+size:end])
    ac.require(hashlib.sha256(b"".join(spans)).hexdigest() == digest,
               f"{caller}: wrong bounds, arguments, cache check or list construction")
    for off, target in ((fill, verify), (add, plus), (a, leaf), (b, leaf), (c, leaf)):
        site = start + off
        dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
        ac.require(dest == target, f"{caller}: wrong transfer at {site:#x}")
        if target == leaf:
            sites.append(dict(caller=caller, entry=start, site=site, resume=site + size,
                              displacement=disp, operand=operand.hex()))
    return sites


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

                name = SCAN
                leaf = address(name)
                caller = "lantern_key_sum_make"
                start = address(caller)
                text = read(start, obj.functions[caller].size)
                verify = named(prefix + "crypto_bls_fast_aggregate_verify_cached")
                plus = named(prefix + "crypto_bls_g1_add")
                sites = transfer(isa, caller, start, text, leaf, read, verify, plus)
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
                    stem = "key-sum-scan"
                    (directory / f"{stem}-{preset}-{profile}.bin").write_bytes(body)
                entries.append(dict(name=name, fork=fork, profile=profile, address=leaf, bias=bias, calls=sites,
                                    body_sha256=hashlib.sha256(body).hexdigest()))
        for name in (SCAN,):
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
