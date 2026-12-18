#!/usr/bin/env python3
"""Bind vote-count normalization and the two signed-block reader transfers."""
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


ROOT = "lantern_node_vote_counts"
CALLERS = ("lantern_node_run",)


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


# Requests at L+16 contain the field displacement (4 then 0) and UINT64_MAX.
# On failure keep the all-ones status. Only success loads the count from L+32.
SETUP = {
    "x86_64": ("48c74424300400000048c7442438ffffffff4c89f7488d742430488d542440",
                "4885c07505488b442440488944242848c74424300000000048c7442438ffffffff4c89f7488d742430488d542440",
                "4885c07505488b4424404889442420488d7c2420488b742408488d7658"),
    "arm64": ("890080d20a008092e92b07a9e00317aae1c30191e2030291",
                "400000b5e04340f9e03700f9090080d20a008092e92b07a9e00317aae1c30191e2030291",
                "400000b5e04340f9e03300f9e083019121630191"),
    "riscv64": ("91427d5316e81aec56850c081010",
                "11e102752ae481427d5316e81aec56850c081010",
                "11e102752ae00a8593858b05"),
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
                dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                ac.require(dest == leaf and site + size <= start + len(text),
                           f"{path}: wrong transfer to {name}")
                reader = address("lantern_node_body_item")
                setup, middle, final = map(bytes.fromhex, SETUP[isa])
                second = site - len(final) - size
                first = second - len(middle) - size
                ac.require(first - len(setup) >= start and read(first - len(setup), len(setup)) == setup
                           and read(first + size, len(middle)) == middle
                           and read(second + size, len(final)) == final, f"{path}: wrong count handoff")
                for call in (first, second):
                    target_addr, _, _ = signed_call(isa, read, call, int(isa == "x86_64"))
                    ac.require(target_addr == reader, f"{path}: wrong list reader")
                sites.append(dict(caller=caller, entry=start, site=site, resume=site + size,
                                  reader=reader, reader_sites=[first, second],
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
