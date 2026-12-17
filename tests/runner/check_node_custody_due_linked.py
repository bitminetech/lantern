#!/usr/bin/env python3
"""Bind the expiry scan, fork gate and guarded finalized-state submission."""
import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
import check_node_store_slot_linked as slot
from check_get_seed_linked import function_image, profiles, signed_call
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses


ROOT = "lantern_node_custody_due"
CALLERS = ("lantern_node_step",)


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    branches = [(8, 24, 0x0062e063), (32, 44, 0x00736063), (56, 4, 0x00029063)]
    ac.require(relocs == [(i, f".local+0x{to:x}", "R_RISCV_BRANCH")
                          for i, to, op in branches],
               f"{name}: unexpected local branches")
    data = bytearray(code)
    for i, to, op in branches:
        ac.require(struct.unpack_from("<I", code, i)[0] == op, f"{name}: wrong branch at {i}")
        delta = to - i
        bits = (((delta >> 12) & 1) << 31 | ((delta >> 5) & 63) << 25 |
                ((delta >> 1) & 15) << 8 | ((delta >> 11) & 1) << 7)
        struct.pack_into("<I", data, i, op | bits)
    ac.check_riscv_instruction_boundaries(data)
    return bytes(data)


# Slot and fork wrappers, Fulu and marker guards, 136-byte proposer stride,
# status and no-match checks, finalized state lookup and custody handoff.
DIVISION = {
    "x86_64": {"mainnet": "b920000000", "minimal": "b908000000"},
    "arm64": {"mainnet": "0a0480d2", "minimal": "0a0180d2"},
    "riscv64": {"mainnet": "636d55088e7213030002", "minimal": "636c55088e722143"},
}
HANDOFF = {
    "x86_64": (
        "4889ef4889bc24180100004889b424200100004c898424280100004c898c2430010000488d7f0848"
        "8db42410010000",
        "4885c0740c48c784241001000000000000488b842410010000488bbc2418010000488bb424200100"
        "004c8b8424280100004c8b8c24300100004889c7488db3d80200004889bc2440010000488dbc2440"
        "010000488d942448010000",
        "4885c0740c48c784244801000000000000488b842448010000488bbc24400100004883f8060f82ba"
        "000000488b84241001000031d2{division}48f7f148ffc0483b83d01600000f8698000000488b8b"
        "981000004885c90f8488000000488bbb90100000488d7c3b08488984241001000048898c24180100"
        "0048c784242001000088000000488db42410010000488d942428010000",
        "4885c075464883bc2428010000ff743b488d7d48",
        "4883f8ff742c488b72504885f67423488b842410010000488983d0160000bf2b00000031d231c945"
        "31c04531c9",
    ),
    "arm64": (
        "e00314aae19f00f9eba300f9eca700f9edab00f9eeaf00f900200091e1c30491",
        "400000b4ff9b00f9e09b40f9e19f40f9eba340f9eca740f9edab40f9eeaf40f961620b91e0b300f9"
        "e2bb00f9e0830591e2a30591",
        "400000b4ffb700f9e0b740f9e2bb40f91f1800f1c3040054e99b40f9{division}2909ca9a290500"
        "916a6a4bf93f010aebe9030054e99b00f9694a48f96a4e48f96902098b4a0300b420210091ea9f00"
        "f9091180d2e9a300f9e1c30491e2230591",
        "400200b5e9a740f93f0500b1e001005480220191",
        "1f0400b160010054212840f9210100b4e99b40f9696a0bf9600580d2020080d2030080d2040080d2"
        "050080d2",
    ),
    "riscv64": (
        "4a85aef5f2f9f6fd7ae221058c11",
        "11c182f10e75ae754e7eee7e126f9385842d2aea32f2080a300a",
        "11c102ee726512769942{division}b3d26202850285689388086da69803b30800637f530696f185"
        "6893888809a69803b30800856893880809a69883b20800a692630f0304138582009af59302800896"
        "f98c11b019",
        "29e1ee727d53638e620213058904",
        "fd5263055502ac6995c18e7285689388086da69823b058001305b0020146814601478147",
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
                ac.require(len(positions) == 1, f"{path}: wrong {caller} sites {positions}")
                site = start + next(iter(positions))
                size = slot.CALL_BYTES[isa]
                flags, setup, prepare, guard, submit = (
                    bytes.fromhex(chunk.format(division=DIVISION[isa][preset])) for chunk in HANDOFF[isa]
                )
                fork = site - len(prepare) - size
                current = fork - len(setup) - size
                find = site + size + len(guard)
                work = find + size + len(submit)
                ac.require(start <= current - len(flags) and work + size <= start + len(text),
                           f"{path}: check sequence outside caller")
                for location, expected in ((current - len(flags), flags), (current + size, setup),
                                           (fork + size, prepare),
                                           (site + size, guard), (find + size, submit)):
                    ac.require(read(location, len(expected)) == expected, f"{path}: wrong guard at {location:#x}")
                for pc, callee in ((current, "lantern_node_store_slot"), (fork, "lantern_node_fork"),
                                   (find, "lantern_node_find_block"),
                                   (work, "lantern_node_work"), (site, name)):
                    dest, disp, operand = signed_call(isa, read, pc, int(isa == "x86_64"))
                    ac.require(dest == address(callee), f"{path}: wrong transfer to {callee}")
                sites.append(dict(caller=caller, entry=start, site=site, resume=site + size,
                                  slot_site=current, fork_site=fork, lookup=find, submission=work,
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
