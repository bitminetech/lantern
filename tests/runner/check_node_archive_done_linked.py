#!/usr/bin/env python3
"""Bind the archive cursor to the checked index insertion handoff."""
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


ROOT = "lantern_node_archive_done"
CALLERS = ("lantern_node_event",)


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


# Event and segment guards, clear busy, call db_add with the record and
# its offset, then publish only on success. The cursor begins at archive_slot.
HANDOFF = {
    "x86_64": (
        "4883f810 0f858e000000 48c783a816000000000000 49837c242000 7469 498b442428 48c1e80d "
        "493b442410 7559 488bbbd0010000 4801df 498d742420 498d542418",
        "4885c0 753b 498b442428 4889442420 488b8390160000 4889442428 498b442418 4889442430 "
        "498b442468 4889442438 488d7c2420 488db388160000", "4881c498000000"),
    "arm64": (
        "3f4100f1 01040054 7f560bf9 a91240f9 c90200b4 a91640f9 29fd4dd3 aa0a40f9 3f010aeb 21020054 "
        "69ea40f9 6002098b a1820091 a2620091",
        "600100b5 a91640f9 6a4a4bf9 e92b06a9 a90e40f9 aa3640f9 e92b07a9 e0830191 10d182d2 6102108b",
        "fb7345a9"),
    "riscv64": (
        "4143 63976208 8568 9388886a a698 23b00800 83b20902 63800206 83b28902 93d2d200 03b30901 "
        "63986204 03b5041d 2695 93850902 13868901",
        "1de9 83b28902 16e0 8568 93880869 a698 83b20800 16e4 83b28901 16e8 83b28906 16ec 0a85 "
        "8568 93888868 b3851401", "8a60"),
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
                prior, before, after = map(bytes.fromhex, HANDOFF[isa])
                site = start + positions[0]
                resolve = site - len(before) - size
                ac.require(resolve - len(prior) >= start and site + size + len(after) <= start + len(text),
                           f"{path}: truncated handoff in {caller}")
                for pc, seq in ((resolve - len(prior), prior), (site - len(before), before), (site + size, after)):
                    ac.require(read(pc, len(seq)) == seq, f"{path}: wrong {caller} handoff at {pc:#x}")
                dest, _, _ = signed_call(isa, read, resolve, int(isa == "x86_64"))
                ac.require(dest == address("lantern_db_add"), f"{path}: wrong archive index call")
                dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                ac.require(dest == leaf, f"{path}: wrong transfer to {name}")
                sites.append(dict(caller=caller, entry=start, site=site, resume=site + size,
                                  db_site=resolve,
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
