#!/usr/bin/env python3
"""Bind the import counts, attestation and slashing loops and justified state lookup."""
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


ROOT = "lantern_node_votes"
CALLERS = ("lantern_node_event",)


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


# Input at NodeEvent_root, output in the event frame. Check both zero-based
# loops, the work tags and block data ID, and the optional justified state.
HANDOFF = {
    "x86_64": (
        "498d7c2458 488d742420",
        "4885c0 0f858e000000 48c744243000000000 4c8b4c2430 4c3b4c2420 731c "
        "bf10000000 31f6 31d2 498b4d48 4531c0",
        "48ff442430 ebd8 48837c242800 7455 488d7d20",
        "48c744243800000000 4883f8ff 7409 488b4250 4889442438 48c744243000000000 "
        "4c8b4c2430 4c3b4c2428 731f bf11000000 488b742438 31d2 498b4d48 4531c0",
        "48ff442430 ebd5"),
    "arm64": (
        "a0620191 e1830191",
        "000500b5 ff3b00f9 e53b40f9 e93340f9 bf0009eb 62010054 "
        "000280d2 010080d2 020080d2 c32640f9 040080d2",
        "e93b40f9 29050091 e93b00f9 f3ffff17 e93740f9 e90200b4 80820091",
        "ff3f00f9 1f0400b1 60000054 292840f9 e93f00f9 ff3b00f9 e53b40f9 e93740f9 bf0009eb "
        "62010054 200280d2 e13f40f9 020080d2 c32640f9 040080d2",
        "e93b40f9 29050091 e93b00f9 f3ffff17"),
    "riscv64": (
        "13858905 8a85",
        "3de5 02e8 c267 8262 63f05702 4145 8145 0146 83368a04 0147",
        "c262 8502 16e8 f9bf a262 63820204 13050902",
        "02ec fd52 63055500 83b20505 16ec 02e8 c267 a262 63f05702 4545 e265 0146 83368a04 0147",
        "c262 8502 16e8 f9bf"),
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
                before, attest, lookup, slash, advance = map(bytes.fromhex, HANDOFF[isa])
                first = site + size + len(attest)
                find = first + size + len(lookup)
                second = find + size + len(slash)
                ac.require(start <= site - len(before) and second + size + len(advance) <= start + len(text),
                           f"{path}: work loops outside caller")
                for pc, expected in ((site - len(before), before), (site + size, attest),
                                     (first + size, lookup), (find + size, slash), (second + size, advance)):
                    ac.require(read(pc, len(expected)) == expected, f"{path}: wrong work loop at {pc:#x}")
                for pc, callee in ((first, "lantern_node_work"), (find, "lantern_node_find_block"),
                                   (second, "lantern_node_work"), (site, name)):
                    dest, disp, operand = signed_call(isa, read, pc, int(isa == "x86_64"))
                    ac.require(dest == address(callee), f"{path}: wrong transfer to {callee}")
                sites.append(dict(caller=caller, entry=start, site=site, resume=site + size,
                                  attestations=first, lookup=find, slashings=second,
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
