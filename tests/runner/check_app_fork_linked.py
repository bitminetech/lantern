#!/usr/bin/env python3
"""Bind the App fork lookup and its six production call sites to executable bytes."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_active_validator_indices_link import executable_mappings
from check_get_seed_linked import function_image, signed_call
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses

LEAF = "lantern_app_fork"
ANCHOR = "lantern_app_main"
CALLERS = tuple("lantern_app_" + name for name in
                ("start", "regrow", "db_archive", "db_state", "state_bytes", "met_sources"))
TARGETS = tuple(f"{os}-{isa}" for isa, systems in ac.OSES.items() for os in systems)
CALL_SIZE = {"x86_64": 5, "arm64": 4, "riscv64": 8}
RV_LOCAL = [(12, 36, "R_RISCV_BRANCH"), (24, 36, "R_RISCV_BRANCH"), (32, 12, "R_RISCV_JAL")]

# Instructions forming the slot, schedule, and output pointers. The post-call
# blocks pair every temporary with its exact reload and check live neighbors.
# AArch64/RV64 expect little-endian instruction bytes, as do the object images.
SETUP = {
    "x86_64": (
        "488d7c0540 488db3f0000000 488d93f8080000",
        "488b4508 488d7830 488db3f0000000 488d542428",
        "4989c4 488d7d30 488db3f0000000 488d942448010000",
        "488d7d20 488db3f0000000 488d542450",
        "498b442408 488d7830 488db3f0000000 488d542440",
        "488b442420 488d7830 488db3f0000000 488d542430",
    ),
    "arm64": (
        "8902098b 20010191 61c20391 62e22391",
        "890640f9 20c10091 61c20391 e2a30191",
        "f50300aa 80c20091 61c20391 e2230691",
        "80820091 61c20391 e2430291",
        "a90640f9 20c10091 61c20391 e2030291",
        "e93340f9 20c10091 61c20391 e2c30191",
    ),
    "riscv64": (
        "ca92 13850204 9385040f 8568 9388888f 33861401",
        "83328900 13850203 9385040f 3000",
        "aa89 13050903 9385040f 3012",
        "13050902 9385040f 1018",
        "83b28900 13850203 9385040f 1010",
        "8262 13850203 9385040f 1008",
    ),
}
RESUME = {
    "x86_64": (
        "488dbb700e0000",
        "4c8b642428 488b7d08",
        "48c784242801000018000000 48c784244001000000000000 4c8b942448010000",
        "48c744242018000000 48c744244800000000 4c8b542450",
        "48c744242018000000 48c744243800000000 4c8b542440",
        "4c8b542430 488b7c2420 488b742428",
    ),
    "arm64": (
        "60c23991",
        "f53740f9 800640f9",
        "090380d2 e9b700f9 ffc300f9 efc740f9",
        "090380d2 e93300f9 ff4700f9 ef4b40f9",
        "090380d2 e93300f9 ff3f00f9 ef4340f9",
        "ef3b40f9 e00746a9",
    ),
    "riscv64": (
        "8568 938808e7 33851401",
        "a269 03358900",
        "e142 16e6 02f2 b27f",
        "e142 16e0 02f4 c27f",
        "e142 16e0 02ec 827f",
        "c26f 0265 a265",
    ),
}


def model_bytes(target, preset):
    body, relocations = function_image(target, preset, None, LEAF)
    if target != "linux-riscv64":
        ac.require(not relocations, f"{target}: unexpected fork leaf relocations")
        return body
    expected = [(off, f".local+{dest:#x}", kind) for off, dest, kind in RV_LOCAL]
    ac.require(relocations == expected, "unexpected RV64 fork leaf relocations")
    image = bytearray(body)
    for off, dest, kind in RV_LOCAL:
        word, = struct.unpack_from("<I", image, off)
        delta = dest - off
        if kind == "R_RISCV_BRANCH":
            ac.require(word & 0xFE000F80 == 0 and word & 0x7F == 0x63,
                       f"expected unrelocated B-type instruction at +{off:#x}")
            immediate = ((delta >> 12 & 1) << 31 | (delta >> 5 & 63) << 25 |
                         (delta >> 1 & 15) << 8 | (delta >> 11 & 1) << 7)
        else:
            ac.require(word == 0x6F, f"expected unrelocated JAL x0 at +{off:#x}")
            immediate = ((delta >> 20 & 1) << 31 | (delta >> 1 & 1023) << 21 |
                         (delta >> 11 & 1) << 20 | (delta >> 12 & 255) << 12)
        struct.pack_into("<I", image, off, word | immediate)
    ac.check_riscv_instruction_boundaries(image)
    return bytes(image)


def resolve(symbols, name, binary):
    found = symbols.get(name, set())
    ac.require(len(found) == 1, f"{binary}: expected one linked {name} symbol")
    return next(iter(found))


def locate(isa, read, caller, extent, index, leaf):
    setup, after = (bytes.fromhex(table[isa][index]) for table in (SETUP, RESUME))
    raw = read(caller, extent)
    ac.require(raw.count(setup) == 1, f"{CALLERS[index]}: expected one complete fork argument setup")
    site = caller + raw.index(setup) + len(setup)
    resume = site + CALL_SIZE[isa]
    dest, displacement, _ = signed_call(isa, read, site, int(isa == "x86_64"))
    ac.require(dest == leaf, f"{CALLERS[index]} at {site:#x}: branch to {dest:#x}, expected {leaf:#x}")
    ac.require(read(resume, len(after)) == after, f"{CALLERS[index]}: unexpected fork output use")
    return dict(caller=CALLERS[index], entry=caller, site=site, resume=resume,
                call_bytes=read(site, CALL_SIZE[isa]).hex(), displacement=displacement)


def check_target(directory, target, nm="llvm-nm", bodies=False):
    os_name, isa = target.split("-", 1)
    profiles = ("",) if isa == "riscv64" else ("", "lx_")
    extension = ".exe" if os_name == "windows" else ""
    reports = []
    for preset in ac.PRESETS:
        app = directory / f"lantern-{preset}{extension}"
        data = app.read_bytes()
        symbols = symbol_addresses(app, nm)
        mappings = list(executable_mappings(data, os_name, isa))
        body = model_bytes(target, preset)

        def read(address, size):
            found = [pos + address - base for base, extent, pos in mappings
                     if base <= address and address + size <= base + extent]
            ac.require(len(found) == 1, f"{app}: no unique RX mapping for {address:#x}+{size:#x}")
            return ac.chunk(data, found[0], size)

        entries = []
        for profile in profiles:
            obj = archive_object(directory, preset, profile, "app", os_name, isa)
            anchor = resolve(symbols, profile + ANCHOR, app)
            obj_anchor = obj.text_labels[profile + ANCHOR]

            def linked(name):
                if isa == "riscv64":
                    return resolve(symbols, name, app)
                return anchor + obj.functions[name].offset - obj_anchor

            leaf = linked(LEAF)
            ac.require(read(leaf, len(body)) == body, f"{app}: linked {profile}fork leaf differs")
            sites = [locate(isa, read, linked(name), obj.functions[name].size, i, leaf)
                     for i, name in enumerate(CALLERS)]
            last = max(x["resume"] for x in sites)
            bias = 0
            if isa == "x86_64":
                ac.require(0 < leaf < last < 2**47, f"{app}: noncanonical placement")
            elif isa == "arm64":
                ac.require(leaf % 4 == 0 and all(x["resume"] % 4 == 0 for x in sites),
                           f"{app}: unaligned placement")
            else:
                bias = 0 if leaf >= 0x80000000 else 0x80000000
                ac.require(0x80000000 <= leaf + bias < last + bias < 0x100000000
                           and leaf % 2 == 0 and all(x["resume"] % 2 == 0 for x in sites),
                           f"{app}: outside the modeled Sail RAM")
            variant = "lx" if profile else "scalar"
            if bodies:
                (directory / f"app-fork-{preset}-{variant}.bin").write_bytes(body)
            entries.append(dict(profile=variant, address=leaf, anchor=anchor, modeled_bias=bias,
                                body_sha256=hashlib.sha256(body).hexdigest(), calls=sites))
        if LEAF in symbols:
            ac.require({x["address"] for x in entries} == symbols[LEAF], f"{app}: unbound {LEAF} entry")
        reports.append(dict(target=target, binary=app.name, preset=preset, bindings=entries,
                            sha256=hashlib.sha256(data).hexdigest(), executable_mappings=mappings))
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--target", required=True, choices=TARGETS)
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--write-bodies", action="store_true")
    args = parser.parse_args()
    for report in check_target(args.directory, args.target, args.nm, args.write_bodies):
        print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
