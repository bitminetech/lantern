#!/usr/bin/env python3
"""Bind the epoch marker, slot lookup and guarded head-state submission."""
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


ROOT = "lantern_node_eth1_check_due"
CALLERS = ("lantern_node_step",)


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


# Check both flags, prepare slot/marker/output, test status and marker,
# require a held state, publish the marker and submit the ETH1_CHECK work.
HANDOFF = {
    "x86_64": ("48f7437010000000 0f84e2000000 48f7437000100000 0f84d4000000 4889ef "
               "4889bc2418010000 4889b42420010000 4c89842428010000 4c898c2430010000 488d7f08 488db42410010000",
               "4885c0740c 48c784241001000000000000 488b842410010000 488bbc2418010000 488bb42420010000 "
               "4c8b842428010000 4c8b8c2430010000 488dbc2410010000 488db378160000 488d942418010000",
               "4885c07546 4883bc241801000000 743b 488d7b18",
               "4883f8ff 742c 488b7250 4885f6 7423 488b842418010000 48898378160000 bf28000000 31d2 31c9 4531c0 4531c9"),
    "arm64": ("693a40f9 3f017cf2 40050054 3f0174f2 00050054 e00314aa e19f00f9 eba300f9 eca700f9 "
              "edab00f9 eeaf00f9 00200091 e1c30491",
              "400000b4 ff9b00f9 e09b40f9 e19f40f9 eba340f9 eca740f9 edab40f9 eeaf40f9 e0c30491 "
              "10cf82d2 6102108b e2e30491",
              "200200b5 e99f40f9 e90100b4 60620091",
              "1f0400b1 60010054 212840f9 210100b4 e99f40f9 693e0bf9 000580d2 020080d2 030080d2 040080d2 050080d2"),
    "riscv64": ("83b20407 13f30201 63040308 0563 33f36200 630f0306 4a85 aef5 f2f9 f6fd 7ae2 2105 8c11",
                "11c1 82f1 0e75 ae75 4e7e ee7e 126f 8811 8568 93888867 b3851401 b011",
                "21e1 ae72 638e0202 13858401",
                "fd52 63055502 ac69 95c1 ae72 8568 93888867 a698 23b05800 13058002 0146 8146 0147 8147"),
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
                flags, prepare, guard, submit = map(bytes.fromhex, HANDOFF[isa])
                current = site - len(prepare) - size
                find = site + size + len(guard)
                work = find + size + len(submit)
                ac.require(start <= current - len(flags) and work + size <= start + len(text),
                           f"{path}: check sequence outside caller")
                for location, expected in ((current - len(flags), flags), (current + size, prepare),
                                           (site + size, guard), (find + size, submit)):
                    ac.require(read(location, len(expected)) == expected, f"{path}: wrong guard at {location:#x}")
                for pc, callee in ((current, "lantern_node_store_slot"), (find, "lantern_node_find_block"),
                                   (work, "lantern_node_work"), (site, name)):
                    dest, disp, operand = signed_call(isa, read, pc, int(isa == "x86_64"))
                    ac.require(dest == address(callee), f"{path}: wrong transfer to {callee}")
                sites.append(dict(caller=caller, entry=start, site=site, resume=site + size,
                                  slot_site=current, lookup=find, submission=work,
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
