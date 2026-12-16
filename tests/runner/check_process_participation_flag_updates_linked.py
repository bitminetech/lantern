#!/usr/bin/env python3
"""Bind the Altair and later flag updates and the call to its linked entry."""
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



ROOT = "lantern_process_participation_flag_updates"
CALLERS = {ROOT: ("lantern_process_epoch",)}


@cache
def image(target, preset, fork, name):
    code, relocs = function_image(target, preset, fork, name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    edges = [(24, 148), (48, 148), (80, 108), (116, 136)]
    ac.require(relocs == [(off, f".local+{to:#x}", "R_RISCV_BRANCH") for off, to in edges],
               f"{name}: wrong local branches")
    code = bytearray(code)
    for off, to in edges:
        patch_local(code, off, "R_RISCV_BRANCH", to)
    ac.check_riscv_instruction_boundaries(code)
    return bytes(code)



def wrapper(isa, level):
    # The caller restores the scratch size and passes state, config, scratch and result.
    # The two branches test the status and the result before the next epoch step.
    before, after = {
        "arm64": ("b70200f9e00313aae10314aae20315aae30316aa",
                  ("a00100b5c90240f9490100b5", "c00200b5c90240f9690200b5", "e00300b5c90240f9890300b5")),
        "riscv64": ("23b059012685ca854e86d286",
                    ("0de583320a0063910202", "21e583320a0063900204", "3de183320a00639f0204")),
        "x86_64": ("4d8934244889df4889ee4c89e24c89e9",
                   ("4885c0752a49837d00007521", "4885c0754b49837d00007542", "4885c0756c49837d00007563")),
    }[isa]
    return bytes.fromhex(before), bytes.fromhex(after[max(level - 5, 0)])


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    os_name, isa = target.split("-")
    reports = []
    get_object = cache(archive_object)
    for path, preset, accelerated in profiles(directory, target):
        app = path.name.startswith("lantern-")
        if not app and (not all_binaries or "-phase0" in path.name):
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
            for level, member in enumerate(ac.FORKS[1:], 1):
                obj = get_object(directory, preset, "", member, os_name, isa)

                def address(symbol):
                    return named(prefix + "lantern_" + member + "_" + symbol.removeprefix("lantern_"))

                for name in CALLERS:
                    leaf = address(name)
                    sites = []
                    for caller in CALLERS[name]:
                        start = address(caller)
                        text = read(start, obj.functions[caller].size)
                        positions = slot.decoded_calls(isa, text, start, leaf)
                        ac.require(len(positions) == 1, f"{path}: wrong {caller} sites {positions}")
                        for off in positions:
                            before, after = wrapper(isa, level)
                            site = start + off
                            resume = site + slot.CALL_BYTES[isa]
                            dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                            ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                                       f"{path}: wrong transfer to {name}")
                            ac.require(off >= len(before) and text[off-len(before):off] == before and
                                       read(resume, len(after)) == after, f"{path}: wrong {caller} setup or reload")
                            sites.append(dict(caller=caller, entry=start, site=site, resume=resume,
                                              displacement=disp, operand=operand.hex()))
                    body = image(target, preset, member, name)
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
                        stem = "process-participation-flag-updates"
                        (directory / f"{stem}-{preset}-{profile}-{level}.bin").write_bytes(body)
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
