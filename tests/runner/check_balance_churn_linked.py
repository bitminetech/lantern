#!/usr/bin/env python3
"""Bind churn limits, the builder quorum, base reward and their complete chains through the active-balance helpers."""

import argparse
import hashlib
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_active_validator_indices_link import executable_mappings, expected_variant
from check_total_active_balance_link import CHAIN, TARGETS, relocated, encode_immediate
from check_sha256_short_linked import symbol_addresses
from check_metrics_observe_linked import mapped_reader
from check_get_seed_linked import signed_call


def root_image(isa, raw, relocs, base, destination, symbol_name):
    if isa != "x86_64":
        return relocated(isa, raw, relocs, base, destination, symbol_name)
    ac.require(len(relocs) == 1, "expected a single helper call")
    offset, symbol, kind = relocs[0]
    ac.require(symbol == symbol_name and kind == "rel32" and raw[offset-1] == 0xe8,
               "expected a rel32 call to the declared callee")
    delta = destination - (base + offset + 4)
    image = bytearray(raw)
    struct.pack_into("<I", image, offset, encode_immediate(delta, 32, 1))
    return bytes(image), [dict(site=base+offset, target=destination, displacement=delta)]


def reward_image(isa, raw, relocs, read, base, destinations):
    targets = [symbol for _, symbol, _ in relocs if not symbol.startswith(".local+")]
    ac.require(targets == list(destinations), "unexpected reward call order")
    transfers = []
    image = raw
    for item in relocs:
        offset, symbol, _ = item
        if symbol.startswith(".local+"):
            image, _ = relocated(isa, image, [item], base, None, None)
            continue
        target = destinations[symbol]
        image, calls = root_image(isa, image, [item], base, target, symbol)
        dest, _, _ = signed_call(isa, read, base, offset)
        ac.require(dest == target, f"wrong decoded destination for {symbol}")
        transfers.extend(calls)
    return image, transfers


def check_target(directory, target, nm, bodies, function):
    os_name, isa = target.split("-")
    extension = ".exe" if os_name == "windows" else ""
    profiles = ("scalar",) if isa == "riscv64" else ("scalar", "lx")
    nested = {"lantern_get_activation_exit_churn_limit": "lantern_get_balance_churn_limit",
              "lantern_get_activation_churn_limit": "lantern_get_exit_churn_limit"}
    helper = nested.get(function, function)
    forks = ("gloas",) if helper in ("lantern_get_exit_churn_limit",
                                              "lantern_get_builder_payment_quorum_threshold") else ("electra", "fulu", "gloas")
    chain = ((function, helper) if function in nested else (function,)) + tuple(CHAIN)
    reward = function == "lantern_get_base_reward_per_increment"
    if reward:
        forks = ("altair", "bellatrix", "capella", "deneb", "electra", "fulu", "gloas")
        chain = (function, "lantern_integer_squareroot") + tuple(CHAIN)
    proposer = function == "lantern_get_proposer_reward"
    if proposer:
        forks = ("phase0",)
        chain = (function, "lantern_get_base_reward", "lantern_integer_squareroot") + tuple(CHAIN)
    validator_reward = function == "lantern_get_base_reward"
    if validator_reward:
        forks = ("phase0", "altair", "bellatrix", "capella", "deneb", "electra", "fulu", "gloas")
    sidecar = function == "lantern_verify_data_column_sidecar"
    if sidecar:
        forks = ("fulu", "gloas")
    reports = []
    for preset in ac.PRESETS:
        path = directory / f"lantern-{preset}{extension}"
        data = path.read_bytes()
        mappings = tuple(executable_mappings(data, os_name, isa))
        read = mapped_reader(data, mappings, path)
        symbols = symbol_addresses(path, nm)

        def address(name):
            choices = symbols.get(name, ())
            ac.require(len(choices) == 1, f"{path}: missing or ambiguous {name}")
            return next(iter(choices))

        bindings = []
        for profile in profiles:
            chunks = {}
            entries = []
            for fork in forks:
                prefix = ("lx_" if profile == "lx" else "") + f"lantern_{fork}_"
                if function == "lantern_get_consolidation_churn_limit":
                    # Electra and Fulu subtract the cap locally. Gloas divides the active balance directly.
                    previous = ("lantern_get_balance_churn_limit",) if fork != "gloas" else ()
                    chain = (function,) + previous + tuple(CHAIN)
                if validator_reward:
                    prefix_calls = () if fork == "phase0" else ("lantern_get_base_reward_per_increment",)
                    chain = (function,) + prefix_calls + ("lantern_integer_squareroot",) + tuple(CHAIN)
                if sidecar:
                    chain = (function, "lantern_get_blob_parameters") if fork == "fulu" else (function,)
                names = [prefix + symbol.removeprefix("lantern_") for symbol in chain]
                bases = [address(name) for name in names]
                entries.append(bases[0])
                spans, calls = [], []
                for i, (symbol, base) in enumerate(zip(chain, bases, strict=True)):
                    raw, relocs = expected_variant(isa, symbol, os_name, preset, fork)
                    if sidecar and i + 1 == len(chain):
                        expected, transfers = relocated(isa, raw, relocs, base, None, None)
                    elif (proposer or (validator_reward and fork != "phase0")) and i == 0:
                        expected, transfers = reward_image(isa, raw, relocs, read, base, {chain[1]: bases[1]})
                    elif (reward or validator_reward or proposer) and symbol in ("lantern_get_base_reward", "lantern_get_base_reward_per_increment"):
                        destinations = {CHAIN[0]: bases[i+2], "lantern_integer_squareroot": bases[i+1]}
                        expected, transfers = reward_image(isa, raw, relocs, read, base, destinations)
                    elif (reward or validator_reward or proposer) and symbol == "lantern_integer_squareroot":
                        expected, transfers = relocated(isa, raw, relocs, base, None, None)
                    elif symbol not in CHAIN:
                        symbol_name = chain[i + 1]
                        expected, transfers = root_image(isa, raw, relocs, base, bases[i + 1], symbol_name)
                        offset, _, _ = next(item for item in relocs if item[1] == symbol_name)
                        dest, _, _ = signed_call(isa, read, base, offset)
                        ac.require(dest == bases[i + 1], f"{path}: wrong decoded callee address")
                    else:
                        has_callee = i + 1 < len(chain)
                        expected, transfers = relocated(isa, raw, relocs, base,
                                                        bases[i+1] if has_callee else None,
                                                        chain[i+1] if has_callee else None)
                    mapped = read(base, len(raw) + (2 if isa == "riscv64" else 0))
                    ac.require(mapped[:len(raw)] == expected, f"{path}: {names[i]} differs from model")
                    ac.require(isa == "x86_64" or base % 4 == 0, f"{path}: unaligned entry")
                    ac.require(base not in chunks, f"{path}: duplicate entry")
                    chunks[base] = mapped
                    spans.append(dict(symbol=names[i], address=base, code_bytes=len(raw),
                                      fetch_bytes=len(mapped), sha256=hashlib.sha256(mapped).hexdigest()))
                    calls.extend(transfers)
                bindings.append(dict(profile=profile, fork=fork, address=bases[0], code=spans, calls=calls))
            ranges = sorted((p, p+len(b)) for p,b in chunks.items())
            ac.require(all(x[1] <= y[0] for x, y in zip(ranges, ranges[1:])), "overlapping code spans")
            start = ranges[0][0] & ~4095
            end = ranges[-1][1]
            ac.require(0 < end-start < 0x10000000, "invalid mapping extent")
            ac.require(isa != "x86_64" or end < 2**47, "noncanonical image")
            if isa == "riscv64":
                slide = 0 if start >= 0x80000000 else 0x80000000-start
                ac.require(0x80000000 <= start+slide and end+slide <= 0x100000000, "Sail image outside RAM")
                for entry in bindings:
                    entry["sail_text_slide"] = slide
            if bodies:
                region = bytearray(end-start)
                for address_, chunk in chunks.items():
                    region[address_-start:address_-start+len(chunk)] = chunk
                header = struct.pack("<" + "Q" * (len(entries)+1), len(region), *(p-start for p in entries))
                stem = function.removeprefix("lantern_").replace("_", "-")
                (directory / f"{stem}-{preset}-{profile}.bin").write_bytes(header + region)
        reports.append(dict(target=target, preset=preset, binary=path.name, bindings=bindings,
                            sha256=hashlib.sha256(data).hexdigest(), executable_mappings=mappings))
    return reports


def main(function):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--target", required=True, choices=TARGETS)
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--write-bodies", action="store_true")
    args = parser.parse_args()
    for report in check_target(args.directory, args.target, args.nm, args.write_bodies, function):
        print(json.dumps(report, sort_keys=True))
