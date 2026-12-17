#!/usr/bin/env python3
"""Bind both digest masks and all four ordered subnet changes."""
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


ROOT = "lantern_node_subnet_topics"
CALLERS = ("lantern_node_subscribe",)


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


# In order, unsubscribe then subscribe for beacon attestation and then sync
# committee. Check input order, digest, result slots, status, both bit tests,
# both topic and event constants, and the subnet loop back edge.
LOOPS = {
    "x86_64": (
        ("488b4424104889442440488b4424084889442448488b83100200004889442450488d7c2440488d742458",
         "4885c00f85a403000048c744246800000000488b7424684883fe407346480fa37424587337bf03000000488b93f0000000b90e000000",
         "488b742468480fa37424607314bf03000000488b542450b90e000000", "48ff442468ebaf"),
        ("488b4424084889442440488b4424104889442448488b83100200004889442450488d7c2440488d742458",
         "4885c00f851203000048c744246800000000488b7424684883fe407346480fa37424587337bf03000000488b93f0000000b90d000000",
         "488b742468480fa37424607314bf03000000488b542450b90d000000", "48ff442468ebaf"),
        ("488b4424104889442440488b4424084889442448488b83100200004889442450488d7c2440488d742458",
         "4885c00f852202000048c744246800000000488b7424684883fe407346480fa37424587337bf08000000488b93f0000000b90e000000",
         "488b742468480fa37424607314bf08000000488b542450b90e000000", "48ff442468ebaf"),
        ("488b4424084889442440488b4424104889442448488b83100200004889442450488d7c2440488d742458",
         "4885c00f859001000048c744246800000000488b7424684883fe407346480fa37424587337bf08000000488b93f0000000b90d000000",
         "488b742468480fa37424607314bf08000000488b542450b90d000000", "48ff442468ebaf"),
    ),
    "arm64": (
        ("fb6b08a9690a41f9e94b00f9e0030291e1630291",
         "001700b5190080d23f0301f162020054e94f40f92925d99ac9010036600080d2e10319aa627a40f9c30180d2",
         "e95340f92925d99ac9000036600080d2e10319aae24b40f9c30180d2", "39070091edffff17"),
        ("fa6f08a9690a41f9e94b00f9e0030291e1630291",
         "801300b5190080d23f0301f162020054e94f40f92925d99ac9010036600080d2e10319aa627a40f9a30180d2",
         "e95340f92925d99ac9000036600080d2e10319aae24b40f9a30180d2", "39070091edffff17"),
        ("fb6b08a9690a41f9e94b00f9e0030291e1630291",
         "200e00b5190080d23f0301f162020054e94f40f92925d99ac9010036000180d2e10319aa627a40f9c30180d2",
         "e95340f92925d99ac9000036000180d2e10319aae24b40f9c30180d2", "39070091edffff17"),
        ("fa6f08a9690a41f9e94b00f9e0030291e1630291",
         "a00a00b5190080d23f0301f162020054e94f40f92925d99ac9010036000180d2e10319aa627a40f9a30180d2",
         "e95340f92925d99ac9000036000180d2e10319aae24b40f9a30180d2", "39070091edffff17"),
    ),
    "riscv64": (
        ("66f062f483b2042116f808102c18",
         "6317052a814b9302000463f25b04e272b3d2720193f21200638902020d45de85f078b946",
         "8662b3d2720193f21200638a02000d45de854276b946", "850b6dbf"),
        ("62f066f483b2042116f808102c18",
         "63150524814b9302000463f25b04e272b3d2720193f21200638902020d45de85f078b546",
         "8662b3d2720193f21200638a02000d45de854276b546", "850b6dbf"),
        ("66f062f483b2042116f808102c18",
         "6312051a814b9302000463f25b04e272b3d2720193f21200638902022145de85f078b946",
         "8662b3d2720193f21200638a02002145de854276b946", "850b6dbf"),
        ("62f066f483b2042116f808102c18",
         "63100514814b9302000463f25b04e272b3d2720193f21200638902022145de85f078b546",
         "8662b3d2720193f21200638a02002145de854276b546", "850b6dbf"),
    ),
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
                ac.require(len(positions) == 4, f"{path}: wrong {caller} sites {positions}")
                size = slot.CALL_BYTES[isa]
                for offset, loop in zip(sorted(positions), LOOPS[isa], strict=True):
                    prepare, current, upcoming, advance = map(bytes.fromhex, loop)
                    site = start + offset
                    first = site + size + len(current)
                    second = first + size + len(upcoming)
                    ac.require(start <= site - len(prepare) and second + size + len(advance) <= start + len(text),
                               f"{path}: subnet loop outside caller")
                    for pc, expected in ((site - len(prepare), prepare), (site + size, current),
                                         (first + size, upcoming), (second + size, advance)):
                        ac.require(read(pc, len(expected)) == expected, f"{path}: wrong loop at {pc:#x}")
                    for pc, callee in ((first, "lantern_node_sub"), (second, "lantern_node_sub"), (site, name)):
                        dest, disp, operand = signed_call(isa, read, pc, int(isa == "x86_64"))
                        ac.require(dest == address(callee), f"{path}: wrong transfer to {callee}")
                    sites.append(dict(caller=caller, entry=start, site=site, resume=site + size,
                                      current=first, upcoming=second, displacement=disp, operand=operand.hex()))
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
