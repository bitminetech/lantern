#!/usr/bin/env python3
"""Check each linked committee cache initialization body and app publication path."""

import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_committee_cache_size_linked import call_target, overflow_guard, resume_target, riscv_b_displacement
from check_sha256_short_linked import executable_text, symbol_addresses

FN = "lantern_committee_cache_init"
APP = "lantern_app_state_cache"
APP_MAIN = "lantern_app_main"
LEAN_ISA = {"x86_64": "X86_64", "arm64": "ARM64", "riscv64": "RISCV64"}


def patch_local(body, relocs, isa):
    if isa != "riscv64":
        ac.require(not relocs, "unexpected initialization relocation")
        return body
    ac.require(len(relocs) == 2, "expected the two local RV64 failure branches")
    result = bytearray(body)
    destinations = set()
    for offset, target, kind in relocs:
        ac.require(kind == "R_RISCV_BRANCH" and target.startswith(".local+0x"),
                   "initialization relocation must stay inside its body")
        destination = int(target.removeprefix(".local+"), 16)
        destinations.add(destination)
        distance = destination - offset
        ac.require(0 <= destination < len(body) and distance % 2 == 0 and -4096 <= distance < 4096,
                   "invalid initialization branch displacement")
        word, = struct.unpack_from("<I", body, offset)
        ac.require(word & 0x707F == 0x6063,
                   "expected a local BLTU")
        word &= ~0xFE000F80
        imm = distance & 0x1FFF
        word |= ((imm >> 12) << 31) | ((imm >> 5 & 0x3F) << 25)
        word |= ((imm >> 1 & 0xF) << 8) | ((imm >> 11 & 1) << 7)
        ac.require(riscv_b_displacement(word) == distance, "incorrect linked failure displacement")
        struct.pack_into("<I", result, offset, word)
    ac.require(len(destinations) == 1, "both failures must reach the common epilogue")
    return bytes(result)


# Prefixes immediately after the actual allocator branch. They copy the checked extent
# into the fresh header, save the pointer in the output slot and pass two buffer pointers.
PREPARE = {
    "x86_64": bytes.fromhex("488b4c2408 488908 4889442408 4889c6 4889e7 4c8b93f8080000"),
    "arm64": bytes.fromhex("e90f40f9 090000f9 e00f00f9 e10300aa e0430091 6f7e44f9"),
    "riscv64": bytes.fromhex("a262 23305500 2ae4 aa85 0a85"),
}

PUBLISH = {
    "x86_64": bytes.fromhex("488b442408 48898328050000"),
    "arm64": bytes.fromhex("e00f40f9 6ac20391 401d02f9"),
    "riscv64": bytes.fromhex("2265 93028052 a692 23b0a200"),
}


def check_publish(read, isa, guard):
    fallback = overflow_guard(read, isa, guard)
    stores = PUBLISH[isa]
    ac.require(read(fallback - len(stores), len(stores)) == stores,
               "successful initialization must publish the privately saved pointer")
    expected_guard_size = {"x86_64": 5, "arm64": 4, "riscv64": 2}[isa]
    ac.require(fallback - len(stores) == guard + expected_guard_size,
               "initialization status branch must guard the entire publication")
    return fallback


def check_prepare(read, isa, guard, fallback):
    ac.require(overflow_guard(read, isa, guard) == fallback,
               "checked sizing failure must skip mapping, initialization and publication")
    if isa == "x86_64":
        start = guard + (5 if read(guard + 3, 1) == b"\x75" else 9)
        ac.require(read(start, 5) == bytes.fromhex("488b7c2408") and
                   read(start + 5, 1) == b"\xe8", "mapping must use the checked size")
        activation = start + 10
        ac.require(read(activation, 3) == bytes.fromhex("4885c0"), "missing mapping result test")
        if read(activation + 3, 1) == b"\x74":
            end = activation + 5
            branch = struct.unpack("<b", read(activation + 4, 1))[0]
        else:
            ac.require(read(activation + 3, 2) == b"\x0f\x84", "missing mapping failure branch")
            end = activation + 9
            branch = struct.unpack("<i", read(activation + 5, 4))[0]
        ac.require(end + branch == fallback, "mapping failure bypasses cache creation")
        map_pc, _, map_entry = call_target(read, isa, start + 6, "rel32")
    elif isa == "arm64":
        ac.require(read(guard + 4, 4) == bytes.fromhex("e00f40f9"),
                   "mapping must use the checked size")
        map_pc, test, map_entry = call_target(read, isa, guard + 8, "call")
        word, = struct.unpack("<I", read(test, 4))
        disp = (word >> 5 & 0x7ffff)
        disp = (disp ^ 0x40000) - 0x40000
        ac.require(word & 0xFF00001F == 0xB4000000 and test + disp * 4 == fallback,
                   "mapping failure bypasses cache creation")
        end = test + 4
    else:
        ac.require(read(guard + 2, 2) == bytes.fromhex("2265"),
                   "mapping must use the checked size")
        map_pc, test, map_entry = call_target(read, isa, guard + 4, "R_RISCV_CALL")
        half, = struct.unpack("<H", read(test, 2))
        imm = (half >> 12 & 1) << 8 | (half >> 10 & 3) << 3 | (half >> 5 & 3) << 6
        imm |= (half >> 3 & 3) << 1 | (half >> 2 & 1) << 5
        ac.require(half & 0xE383 == 0xC101 and test + (imm ^ 0x100) - 0x100 == fallback,
                   "mapping failure bypasses cache creation")
        end = test + 2
    prepare = PREPARE[isa]
    ac.require(read(end, len(prepare)) == prepare, "initialization arguments and size header differ")
    return map_pc, map_entry, end


def validate_dispatch(read, isa, transfer_points):
    """Check the unsigned fork thresholds and their forward skip edges."""
    for index, (site, resume) in enumerate(transfer_points[:-1], start=1):
        following, _ = transfer_points[index]
        if isa == "x86_64":
            comparison = bytes.fromhex("4983fa") + bytes((index,))
            ac.require(read(site - 6, 4) == comparison and read(site - 2, 1) == b"\x73",
                       "incorrect SysV fork comparison")
            skip = site + struct.unpack("<b", read(site - 1, 1))[0]
            compare_bytes = 6 if index < len(transfer_points) - 1 else 0
        elif isa == "arm64":
            cmp_word, cond = struct.unpack("<II", read(site - 8, 8))
            ac.require(cmp_word == (0xF10001FF | index << 10) and cond & 0xFF00001F == 0x54000002,
                       "incorrect AAPCS64 fork comparison")
            immediate = cond >> 5 & 0x7FFFF
            skip = site - 4 + 4 * ((immediate ^ 0x40000) - 0x40000)
            compare_bytes = 8 if index < len(transfer_points) - 1 else 0
        else:
            imm, cond = struct.unpack("<HI", read(site - 6, 6))
            ac.require(imm == (0x4F01 | index << 2) and cond & 0x01FFF07F == 0x01EFF063,
                       "incorrect LP64D fork comparison")
            skip = site - 4 + riscv_b_displacement(cond)
            compare_bytes = 6 if index < len(transfer_points) - 1 else 0
        ac.require(resume <= skip == following - compare_bytes, "incorrect fork dispatch edge")


def app_calls(build, target, preset):
    os_name, isa = target.split("-", 1)
    app = ac.object_path(build, os_name, isa, preset, "app")
    if app.is_file():
        data = app.read_bytes()
    else:
        archive = build / target / f"liblantern-{preset}.a"
        data = subprocess.run(["ar", "-p", archive, "app.o"], check=True, capture_output=True).stdout
    obj = ac.parse_object(data, os_name, isa)
    info = ac.normalize_slice(obj, APP)
    delta = obj.functions[APP].offset - obj.functions[APP_MAIN].offset
    def calls(suffix):
        return [(offset, name, kind) for offset, name, kind in info.relocations if name.endswith(suffix)]
    map_delta = obj.functions["lantern_app_map"].offset - obj.functions[APP].offset
    return calls("_committee_cache_init"), calls("_committee_cache_size"), delta, map_delta


def check(path, target, preset, build, nm, output_bodies=None):
    os_name, isa = target.split("-", 1)
    text_base, text = executable_text(path, os_name, isa)
    symbols = symbol_addresses(path, nm)
    _, _, images, relocs, variants = ac.parse_lean_image(ac.lean_image_path(ac.ROOT, isa, FN), isa)

    def read(address, length):
        return ac.chunk(text, address - text_base, length)

    def only_address(symbol):
        values = symbols.get(symbol, ())
        ac.require(len(values) == 1, f"{path}: expected one {symbol} entry")
        return next(iter(values))

    sites, size_sites, app_delta, map_delta = app_calls(build, target, preset)
    ac.require([name for _, name, _ in sites] ==
               [f"lantern_{fork}_committee_cache_init" for fork in ac.FORKS], "unexpected app fork order")
    prefixes = ("",) if isa == "riscv64" else ("", "lx_")
    # Both application copies share a local symbol on ELF and Mach-O. Identify
    # the copy by its actual Phase0 transfer and check every arm of its dispatch.
    app_bases = symbols.get(APP, set()) | symbols.get(f"lx_{APP}", set())
    if os_name == "macos":
        # Apple ld strips this temporary local symbol. The app object's main
        # entry and helper are in one unchanged text span. Check the resulting
        # caller placement against every actual fork transfer below.
        app_bases = {only_address(pre + APP_MAIN) + app_delta for pre in prefixes}
    ac.require(len(app_bases) == len(prefixes), f"{path}: expected application copies")
    seen = set()
    bindings = []
    for pre in prefixes:
        phase0 = only_address(pre + sites[0][1])
        offset, _, kind = sites[0]
        matching = [base for base in app_bases if call_target(read, isa, base + offset, kind)[2] == phase0]
        ac.require(len(matching) == 1, f"{path}: ambiguous {pre or 'scalar'} application copy")
        base = matching[0]
        _, guard, _ = call_target(read, isa, base + sites[-1][0], sites[-1][2])
        fallback = check_publish(read, isa, guard)
        _, size_guard, _ = call_target(read, isa, base + size_sites[-1][0], size_sites[-1][2])
        map_pc, map_entry, preparation = check_prepare(read, isa, size_guard, fallback)
        expected_map = (only_address("lantern_app_map") if isa == "riscv64" else base + map_delta)
        ac.require(map_entry == expected_map, f"{path}: wrong app allocator destination")
        init_dispatch = [call_target(read, isa, base + offset, kind)[:2] for offset, _, kind in sites]
        size_dispatch = [call_target(read, isa, base + offset, kind)[:2] for offset, _, kind in size_sites]
        validate_dispatch(read, isa, init_dispatch)
        validate_dispatch(read, isa, size_dispatch)
        for fork, (offset, name, kind), (size_offset, size_name, size_kind) in zip(ac.FORKS, sites, size_sites):
            size_site, size_resume, sized_at = call_target(read, isa, base + size_offset, size_kind)
            ac.require(size_name == f"lantern_{fork}_committee_cache_size" and
                       sized_at == only_address(pre + size_name), f"{path}: wrong verified sizing target")
            ac.require(size_resume == size_guard or resume_target(read, isa, size_resume) == size_guard,
                       f"{path}: sizing return misses its guard")
            entry = only_address(pre + name)
            site, resume, destination = call_target(read, isa, base + offset, kind)
            ac.require(destination == entry, f"{path}: incorrect {pre}{fork} initialization call target")
            ac.require(resume == guard or resume_target(read, isa, resume) == guard,
                       f"{path}: {pre}{fork} sizing return misses the status guard")
            indices = [i for os, p, f, i in variants if os in (None, os_name) and p == preset and f == fork]
            ac.require(len(indices) == 1, f"{target}/{preset}/{fork}: missing or ambiguous proof image")
            idx = indices[0]
            expected = patch_local(images[idx], relocs[idx], isa)
            actual = read(entry, len(expected))
            ac.require(actual == expected, f"{path}: {pre}{name} differs from its modeled bytes")
            ac.require(entry not in seen and (isa == "x86_64" or entry % 4 == 0),
                       f"{path}: overlapping or improperly aligned entries")
            seen.add(entry)
            # Sail can fetch four bytes at the final compressed return.
            if isa == "riscv64" and len(actual) % 4 == 2:
                actual = read(entry, len(actual) + 2)
            label = f"{target}-{preset}-{pre}{fork}"
            if output_bodies:
                (output_bodies / f"{label}.bin").write_bytes(actual)
            bindings.append(dict(fork=fork, profile="lx" if pre else "scalar", body=label,
                                 call=hex(site), resume=hex(resume), entry=hex(entry), body_bytes=len(expected), size=len(actual),
                                 offset=entry - resume if isa == "x86_64" else entry - site,
                                 status_guard=hex(guard), optional_cache_fallback=hex(fallback), sizing_call=hex(size_site),
                                 sizing_entry=hex(sized_at), allocate_call=hex(map_pc),
                                 allocate_entry=hex(map_entry), prepare=hex(preparation),
                                 sha256=hashlib.sha256(actual).hexdigest()))
    local = symbols.get(FN, set())
    ac.require(not local or local == seen, f"{path}: local initialization symbols disagree with reachable copies")
    return dict(binary=str(path), target=target, preset=preset,
                binary_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                executable_text_vaddr=hex(text_base), bindings=bindings)


def write_placement_proof(path, isa, records):
    proof = f"Lantern.{LEAN_ISA[isa]}.{FN}" if isa == "riscv64" else f"Lantern.Proofs.{LEAN_ISA[isa]}.{FN}"
    lines = [
        f"import LanternProofs.{LEAN_ISA[isa]}.{FN}.Equal",
        "",
        f"open {proof}",
    ]
    for record in records:
        preset = record["preset"]
        for binding in record["bindings"]:
            fork = binding["fork"]
            entry = binding["entry"]
            resume = binding["resume"]
            lines.extend((
                "",
                f"example : PlacementWitness .{preset} .{fork} {entry} {resume} :=",
                f"  nonVacuityAt .{preset} .{fork} {entry} {resume} (by unfold PlacementRange; decide)",
            ))
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=[f"{os}-{isa}" for isa, oses in ac.OSES.items() for os in oses])
    parser.add_argument("--build", type=Path, default=ac.ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--bodies", type=Path)
    parser.add_argument("--placement-proof", type=Path)
    args = parser.parse_args()
    if args.bodies:
        args.bodies.mkdir(parents=True, exist_ok=True)
    records = []
    for preset in ac.PRESETS:
        suffix = ".exe" if args.target.startswith("windows-") else ""
        path = args.build / args.target / f"lantern-{preset}{suffix}"
        record = check(path, args.target, preset, args.build, args.nm, args.bodies)
        records.append(record)
        print(json.dumps(record))
    if args.placement_proof:
        write_placement_proof(args.placement_proof, args.target.split("-", 1)[1], records)


if __name__ == "__main__":
    main()
