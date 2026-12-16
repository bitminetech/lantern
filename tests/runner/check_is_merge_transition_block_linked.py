#!/usr/bin/env python3
"""Bind the Bellatrix merge-block predicate and the two calls to its linked entry."""
import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_sha256_at_linked import patch_local
import check_node_store_slot_linked as slot
from check_get_seed_linked import function_image, profiles, signed_call
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses



ROOT = "lantern_is_merge_transition_block"
CALLERS = {ROOT: ("lantern_is_execution_enabled", "lantern_on_block")}


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "bellatrix", name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    edges = [(192, 224), (196, 220), (216, 44)]
    ac.require(relocs == [(off, f".local+{to:#x}", "R_RISCV_BRANCH") for off, to in edges],
               f"{name}: wrong local branches")
    code = bytearray(code)
    for off, to in edges:
        patch_local(code, off, "R_RISCV_BRANCH", to)
    ac.check_riscv_instruction_boundaries(code)
    return bytes(code)



def wrapper(isa, which):
    # The leaf always succeeds. Bind the argument register setup and continuation.
    if which == 0:
        before, after = {
            "arm64": ("f30300aaf40301aaf50302aae2830191", "e00313aae1a30191"),
            "riscv64": ("aa842e89b2890a86", "26852c00"),
            "x86_64": ("4889fb4889f54989d4488d542420", "4889df488d742428"),
        }[isa]
    else:
        before, after = {
            "arm64": ("e00315aa212f40f9293340f92103018be2230691", "290080d2ca0240f9"),
            "riscv64": ("4e8583b20b0683b58b05de953012", "854216f0"),
            "x86_64": ("4c89e7488b0424488b4860488b70584801c6488d942448010000", "48c744244001000000"),
        }[isa]
    return bytes.fromhex(before), bytes.fromhex(after)


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    os_name, isa = target.split("-")
    reports = []
    get_object = cache(archive_object)
    for path, preset, accelerated in profiles(directory, target):
        app = path.name.startswith("lantern-")
        if not app and (not all_binaries or "-bellatrix" not in path.name):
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
            member = "bellatrix"
            obj = get_object(directory, preset, "", member, os_name, isa)
            def address(symbol):
                return named(prefix + "lantern_bellatrix_" + symbol.removeprefix("lantern_"))

            for name in CALLERS:
                leaf = address(name)
                sites = []
                for which, caller in enumerate(CALLERS[name]):
                    start = address(caller)
                    text = read(start, obj.functions[caller].size)
                    positions = slot.decoded_calls(isa, text, start, leaf)
                    ac.require(len(positions) == 1, f"{path}: wrong {caller} sites {positions}")
                    for off in positions:
                        before, after = wrapper(isa, which)
                        site = start + off
                        resume = site + slot.CALL_BYTES[isa]
                        dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                        ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                                   f"{path}: wrong transfer to {name}")
                        ac.require(off >= len(before) and text[off-len(before):off] == before and
                                   read(resume, len(after)) == after, f"{path}: wrong {caller} setup or reload")
                        sites.append(dict(caller=caller, entry=start, site=site, resume=resume,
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
                    stem = "is-merge-transition-block"
                    (directory / f"{stem}-{preset}-{profile}.bin").write_bytes(body)
                entries.append(dict(name=name, profile=profile, address=leaf, bias=bias, calls=sites, member=member,
                                    body_sha256=hashlib.sha256(body).hexdigest()))
        for name in CALLERS:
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
