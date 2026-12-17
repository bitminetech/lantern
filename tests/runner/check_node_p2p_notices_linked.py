#!/usr/bin/env python3
"""Bind both notice folds, wakeup publication and conditional delivery."""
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


ROOT = "lantern_node_p2p_notices"
CALLERS = ("lantern_node_step",)


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


# Each step loop starts with the actions pointer, resets wakeup to UINT64_MAX,
# bounds the cursor and supplies the three words. After the fold it publishes
# the time and dispatches on a nonzero result before advancing by record size.
HANDOFF = {
    "x86_64": (
        "488bbc2480000000 48c7442470ffffffff 488b4708 4801f8 488b4f10 4801c1 48898c2440010000 "
        "483b842440010000 0f8381000000 4889842438010000 488b4808 48898c2410010000 488b4810 "
        "48898c2418010000 488b4c2470 48898c2420010000 488dbc2410010000 488db42428010000",
        "4885c0 753a 488b842430010000 4889442470 4883bc242801000000 7412 488bbc2438010000 488b742430",
        "488b842438010000 480300 e971ffffff"),
    "arm64": (
        "e06340f9 09008092 e95b00f9 09a840a9 0900098b 2a010a8b eab300f9 eab340f9 3f010aeb "
        "82020054 e9af00f9 2aad40a9 ea2f13a9 ea5b40f9 eaa300f9 e0c30491 e1230591",
        "600100b5 e9ab54a9 ea5b00f9 890000b4 e0af40f9 e13b40f9",
        "e9af40f9 2a0140f9 29010a8b ebffff17"),
    "riscv64": (
        "0675 fd52 96e8 83328500 aa92 03330501 1693 1aea 5263 63f26204 16e6 03b38200 9af1 "
        "03b30201 9af5 4663 9af9 8811 ac19",
        "0de1 9262 96e8 ee72 63880200 3265 c265",
        "b262 03b30200 9a92 75bf"),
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
                ac.require(len(positions) == 2, f"{path}: wrong {caller} sites {positions}")
                size = slot.CALL_BYTES[isa]
                prepare, transfer, advance = map(bytes.fromhex, HANDOFF[isa])
                for offset in sorted(positions):
                    site = start + offset
                    notice = site + size + len(transfer)
                    ac.require(start <= site - len(prepare) and notice + size + len(advance) <= start + len(text),
                               f"{path}: notice loop outside caller")
                    for location, expected in ((site - len(prepare), prepare), (site + size, transfer),
                                               (notice + size, advance)):
                        ac.require(read(location, len(expected)) == expected, f"{path}: wrong loop at {location:#x}")
                    for pc, callee in ((notice, "lantern_node_notice"), (site, name)):
                        dest, disp, operand = signed_call(isa, read, pc, int(isa == "x86_64"))
                        ac.require(dest == address(callee), f"{path}: wrong transfer to {callee}")
                    sites.append(dict(caller=caller, entry=start, site=site, resume=site + size,
                                      notice=notice, displacement=disp, operand=operand.hex()))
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
