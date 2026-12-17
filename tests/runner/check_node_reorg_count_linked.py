#!/usr/bin/env python3
"""Bind the head change, both ancestry lookups and the reorg counter update."""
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


ROOT = "lantern_node_reorg_count"
CALLERS = ("lantern_node_head",)


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


# Save new head / look up old head, check old slot, walk parents down to
# that slot, skip the update on either miss, then restore the new head.
HANDOFF = {
    "x86_64": ("48894c2428 488d7b18", "4883f8ff 743d 488b4240 4889442420 488b7c2428",
               "4883f8ff 7424 488b4240 483b442420 7606 488d7a20 ebe4 488d7b18 4889d6 488d9318180000",
               "488b4c2428 488d7b18"),
    "arm64": ("ea3700f9 60620091", "1f0400b1 20020054 292040f9 e93300f9 e03740f9",
              "1f0400b1 60010054 292040f9 ea3340f9 3f010aeb 69000054 20800091 f8ffff17 "
              "60620091 100383d2 6202108b", "ea3740f9 69620091"),
    "riscv64": ("1ae4 13858401", "fd52 63005504 83b20504 16e0 2265",
                "fd52 63055502 83b20504 0263 63755300 13850502 d5b7 13858401 8968 93888881 33861401",
                "2263 93828401"),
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
                lookup = address("lantern_node_find_block")
                save, old, walk, restore = map(bytes.fromhex, HANDOFF[isa])
                second = site - len(walk) - size
                first = second - len(old) - size
                ac.require(start <= first - len(save) and site + size + len(restore) <= start + len(text),
                           f"{path}: head sequence outside caller")
                ac.require(read(first - len(save), len(save)) == save and
                           read(first + size, len(old)) == old and read(second + size, len(walk)) == walk and
                           read(site + size, len(restore)) == restore, f"{path}: wrong ancestry walk")
                for pc, target_pc in ((first, lookup), (second, lookup), (site, leaf)):
                    dest, disp, operand = signed_call(isa, read, pc, int(isa == "x86_64"))
                    ac.require(dest == target_pc, f"{path}: wrong head transfer at {pc:#x}")
                sites.append(dict(caller=caller, entry=start, site=site, resume=site + size,
                                  find_block=lookup, old_site=first, ancestor_site=second,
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
