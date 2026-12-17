#!/usr/bin/env python3
"""Bind the archive interval checks, action reservation and payload publication."""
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


ROOT = "lantern_node_archive_queue"
CALLERS = ("lantern_node_archive",)


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


# Check slot interval, held state, idle cursor, first-slot sentinel and
# unsigned interval division. Reserve the header, pass the view and payload,
# then publish archive_busy before returning to block cleanup.
HANDOFF = {
    "x86_64": ("488b7c2408 488b8b80160000 4885c9 0f84af000000 48837f5000 0f84a4000000 "
               "4883bba816000000 0f8596000000 4c8b8388160000 4983f8ff 741a 488b442418 "
               "31d2 48f7f1 4989c1 4c89c0 31d2 48f7f1 4939c1 766f bf11000000 be78000000",
               "488d7010 488b542408 488b442418 4889442420 488b4250 4889442428 488b8398160000 "
               "4889442430 488b83a0160000 4889442438 488d7c2440 f30f6f02 f30f6f4a10 f30f7f07 f30f7f4f10 488d7c2420",
               "48c783a816000001000000"),
    "arm64": ("69424bf9 c90300b4 4a2b40f9 8a0300b4 6a564bf9 4a0300b5 6a464bf9 5f0500b1 "
              "a0000054 8b0bc99a 4c09c99a 7f010ceb 69020054 200280d2 010f80d2",
              "01400091 492b40f9 fc2706a9 694e4bf9 6a524bf9 e92b07a9 e9030291 504740a9 "
              "304500a9 504741a9 304501a9 e0830191",
              "290080d2 69560bf9"),
    "riscv64": ("8568 93880868 a698 83b20800 6386020a 03330c05 6302030a 8568 9388886a a698 03b30800 "
                "631a0308 8568 93888868 a698 03b30800 fd53 63087300 b3535d02 335e5302 637b7e06 4545 93058007",
                "93050501 6ae0 83320c05 16e4 8568 93888869 a698 83b20800 16e8 8568 9388086a a698 "
                "83b20800 16ec 93020102 03380c00 83388c00 23b00201 23b41201 03380c01 83388c01 23b80201 23bc1201 0a85",
                "8542 8568 9388886a a698 23b05800"),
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
                guard, prepare, publish = map(bytes.fromhex, HANDOFF[isa])
                reserve = site - len(prepare) - size
                ac.require(start <= reserve - len(guard) and site + size + len(publish) <= start + len(text),
                           f"{path}: sequence outside archive")
                for pc, expected in ((reserve - len(guard), guard), (reserve + size, prepare), (site + size, publish)):
                    ac.require(read(pc, len(expected)) == expected, f"{path}: archive handoff mismatch at {pc:#x}")
                for pc, target_pc in ((reserve, address("lantern_node_act")), (site, leaf)):
                    dest, disp, operand = signed_call(isa, read, pc, int(isa == "x86_64"))
                    ac.require(dest == target_pc, f"{path}: wrong archive transfer at {pc:#x}")
                sites.append(dict(caller=caller, entry=start, site=site, resume=site + size, reservation=reserve,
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
