#!/usr/bin/env python3
"""Check each linked cache initializer and its application's preparation path."""

import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_pubkey_cache_size_linked import APP, APP_MAIN, call_target, riscv_b_displacement, signed
from check_sha256_short_linked import executable_text, symbol_addresses

FN = "lantern_pubkey_cache_init"
MAP = "lantern_app_map"
CALL_KIND = {"x86_64": "rel32", "arm64": "call", "riscv64": "R_RISCV_CALL_PLT"}
# Machine instructions for preparing [count, output pointer] before sizing,
# [count, cache] before initialization, and publishing the pending cache.
PREFIX = {
    "x86_64": "4883ec18 4889f8 31d2 b979000000 48f7f1 480500000100 48890424",
    "arm64": "fd7bbea9 fd030091 290f80d2 0008c99a 090080d2 2900a0f2 0000098b e00b00f9",
    "riscv64": "0111 06e8 93029007 33555502 c162 1695 2ae0",
}
SIZER_ARGS = {
    "x86_64": "4889e7 488d742408 4c8b93f8080000",
    "arm64": "e0430091 e1630091 6f7e44f9",
    "riscv64": "0a85 2c00 8568 9388888f a698 83bf0800",
}
MAP_SIZE = {"x86_64": "488b7c2408", "arm64": "e00f40f9", "riscv64": "2265"}
INIT_ARGS = {
    "x86_64": "488b4c2408 488908 4889442408 4889c6 4889e7 4c8b93f8080000",
    "arm64": "e90f40f9 090000f9 e00f00f9 e10300aa e0430091 6f7e44f9",
    "riscv64": "a262 23305500 2ae4 aa85 0a85 8568 9388888f a698 83bf0800",
}
PUBLICATION = {
    "x86_64": "488b442408 48898330050000",
    "arm64": "e90f40f9 6ac20391 492102f9",
    "riscv64": "2263 93020053 a692 23b06200",
}
APP_RETURN = {"x86_64": "31c0 4883c418 c3", "arm64": "000080d2 fd7bc2a8 c0035fd6",
              "riscv64": "0145 c260 0561 8280"}
MAP_PREFIX = {
    "x86_64": "4883ec18 48893c24 4889e7 488d742408",
    "arm64": "fd7bbea9 fd030091 e00b00f9 e0430091 e1630091",
    "riscv64": "0111 06e8 2ae0 0a85 2c00",
}
MAP_RETURN = {"x86_64": "488b442408 4883c418 c3", "arm64": "e00f40f9 fd7bc2a8 c0035fd6",
              "riscv64": "2265 c260 0561 8280"}


def read_u16(read, address):
    return struct.unpack("<H", read(address, 2))[0]


def read_u32(read, address):
    return struct.unpack("<I", read(address, 4))[0]


def patch_local(body, relocs, isa):
    if isa != "riscv64":
        ac.require(not relocs, f"{isa}: unexpected cache initializer relocations")
        return body
    ac.require([o for o, _, _ in relocs] == [0x24, 0x40, 0x7c], "unexpected RISC-V branch sites")
    fixed = bytearray(body)
    for (offset, target, kind), (expected, opcode) in zip(
            relocs, [(0x98, 0x00536063), (0xa0, 0x007ee063), (0x90, 0x00028063)]):
        ac.require(kind == "R_RISCV_BRANCH" and target == f".local+0x{expected:x}",
                   f"unexpected cache branch relocation at +{offset:#x}: {target}")
        word = struct.unpack_from("<I", body, offset)[0]
        ac.require(word == opcode, f"unexpected cache branch instruction at +{offset:#x}")
        imm = (expected - offset) & 0x1fff
        patched = word | ((imm >> 12) << 31) | (((imm >> 5) & 63) << 25)
        patched |= ((imm >> 1) & 15) << 8 | ((imm >> 11) & 1) << 7
        ac.require(riscv_b_displacement(patched) == expected - offset, "invalid RISC-V displacement")
        struct.pack_into("<I", fixed, offset, patched)
    back = struct.unpack_from("<I", body, 0x8c)[0]
    ac.require(back & 0x1fff07f == 0x00029063 and riscv_b_displacement(back) == -12,
               "expected RISC-V loop branch back to the first loop instruction")
    return bytes(fixed)


def match_bytes(read, address, expected):
    want = bytes.fromhex(expected)
    got = read(address, len(want))
    ac.require(got == want, f"{address:#x}: expected {want.hex()}, got {got.hex()}")
    return address + len(want)


def unconditional(read, isa, site):
    if isa == "x86_64":
        raw = read(site, 2)
        ac.require(raw[0] == 0xeb, "expected short fork continuation JMP")
        return site + 2 + signed(raw[1], 8)
    if isa == "arm64":
        word = read_u32(read, site)
        ac.require(word >> 26 == 5, "expected A64 fork continuation B")
        return site + 4 * signed(word & 0x3ffffff, 26)
    half = read_u16(read, site)
    ac.require(half & 0xe003 == 0xa001, "expected RISC-V fork continuation C.J")
    value = (half >> 12 & 1) << 11 | (half >> 11 & 1) << 4 | (half >> 9 & 3) << 8
    value |= (half >> 8 & 1) << 10 | (half >> 7 & 1) << 6 | (half >> 6 & 1) << 7
    value |= (half >> 3 & 7) << 1 | (half >> 2 & 1) << 5
    return site + signed(value, 12)


def guard(read, isa, site, zero):
    if isa == "x86_64":
        site = match_bytes(read, site, "4885c0")
        opcode = read(site, 1)[0]
        if opcode == (0x74 if zero else 0x75):
            return site + 2, site + 2 + signed(read(site + 1, 1)[0], 8)
        ac.require(read(site, 2) == bytes([0x0f, 0x84 if zero else 0x85]),
                   "expected x86 zero/nonzero guard")
        return site + 6, site + 6 + struct.unpack("<i", read(site + 2, 4))[0]
    if isa == "arm64":
        word = read_u32(read, site)
        ac.require(word & 0xff00001f == (0xb4000000 if zero else 0xb5000000),
                   "expected ARM64 x0 zero/nonzero guard")
        return site + 4, site + signed(word >> 5 & 0x7ffff, 19) * 4
    half = read_u16(read, site)
    if half & 0xe383 == (0xc101 if zero else 0xe101):
        imm = (half >> 12 & 1) << 8 | (half >> 10 & 3) << 3 | (half >> 5 & 3) << 6
        imm |= (half >> 3 & 3) << 1 | (half >> 2 & 1) << 5
        return site + 2, site + signed(imm, 9)
    word = read_u32(read, site)
    ac.require(word & 0x01fff07f == (0x00050063 if zero else 0x00051063),
               "expected RISC-V a0 zero/nonzero guard")
    return site + 4, site + riscv_b_displacement(word)


def dispatch(read, isa, rows):
    selector_len = {"x86_64": 6, "arm64": 8, "riscv64": 6}[isa]
    end = rows[-1][1]
    for i, (site, resume, _) in enumerate(rows[:-1], 1):
        if isa == "x86_64":
            expected = "4983fa" + f"{i:02x}" + "7307"
        elif isa == "arm64":
            expected = struct.pack("<II", 0xf10001ff | i << 10, 0x54000062).hex()
        else:
            expected = struct.pack("<HI", 0x4f01 | i << 2, 0x01eff763).hex()
        match_bytes(read, site - selector_len, expected)
        ac.require(unconditional(read, isa, resume) == end, "fork call returns to an unexpected path")
        branch_size = {"x86_64": 2, "arm64": 4, "riscv64": 2}[isa]
        next_selector = rows[i][0] - (selector_len if i < 7 else 0)
        ac.require(next_selector == resume + branch_size, "fork dispatch has a gap or wrong jump target")
    return rows[0][0] - selector_len, end


def app_object(build, os_name, isa, preset):
    path = ac.object_path(build, os_name, isa, preset, "app")
    if path.is_file():
        data = path.read_bytes()
    else:
        archive = build / f"{os_name}-{isa}" / f"liblantern-{preset}.a"
        data = subprocess.run(["ar", "-p", archive, "app.o"], check=True, capture_output=True).stdout
    return ac.parse_object(data, os_name, isa)


def app_calls(obj, suffix):
    sites = [(off, name, kind) for off, name, kind in ac.normalize_slice(obj, APP).relocations
             if name.endswith(suffix)]
    ac.require([name for _, name, _ in sites] ==
               [f"lantern_{fork}{suffix}" for fork in ac.FORKS], f"{suffix}: unexpected fork order")
    return sites


def model_entry(isa, entry):
    if isa == "riscv64":
        # The zero-based linked ELF entry is translated into the Sail RAM window.
        entry += 0x80000000
        allowed = 0x80100000 <= entry <= 0x90000000
    else:
        allowed = 0x10000 <= entry <= 0x200000000
    ac.require(allowed and (isa == "x86_64" or entry % 4 == 0),
               f"initializer entry {entry:#x} outside the {isa} admissibility witness range")
    return entry


def write_placement_proof(path, isa, reports):
    lean_isa = {"x86_64": "X86_64", "arm64": "ARM64", "riscv64": "RISCV64"}[isa]
    ns = f"Lantern.Proofs.{lean_isa}.{FN}"
    premises = " ".join(["(by decide)"] * (2 if isa == "x86_64" else 3))
    max_extent = "0x40000000" if isa == "riscv64" else "2 ^ 32"
    lines = [
        f"import LanternProofs.{lean_isa}.{FN}.Witness",
        "",
        "open Lantern.Reference Lantern.Reference.PubkeyCacheInit",
        f"open {ns}",
        "",
    ]
    for report in reports:
        preset = report["preset"]
        for binding in report["bindings"]:
            label = binding["body"]
            fork = binding["fork"]
            entry = binding["model_entry"]
            lines.extend([
                f"-- {label}",
                "example (n extent : Nat) (hn : n < 2 ^ 64) (he : 8 ≤ extent)",
                f"    (hm : extent ≤ {max_extent}) :",
                f"    ∃ e m a, e.base = {entry} ∧ a.preset = .{preset} ∧ a.fork = .{fork} ∧",
                "      u64At m a.validators = n ∧ a.extent = extent ∧ spec.entry m a ∧ machine.admissible e m a :=",
                f"  placedWitness {entry} .{preset} .{fork} n extent {premises} hn he hm",
                "",
            ])
    path.write_text("\n".join(lines), encoding="utf-8")


def check(path, target, preset, build, nm, output_bodies):
    os_name, isa = target.split("-", 1)
    text_base, text = executable_text(path, os_name, isa)
    symbols = symbol_addresses(path, nm)
    obj = app_object(build, os_name, isa, preset)
    _, _, images, relocs, profiles = ac.parse_lean_image(ac.lean_image_path(ac.ROOT, isa, FN), isa)
    size_sites = app_calls(obj, "_pubkey_cache_size")
    init_sites = app_calls(obj, "_pubkey_cache_init")
    variants = ("",) if isa == "riscv64" else ("", "lx_")

    def read(address, size):
        return ac.chunk(text, address - text_base, size)

    def address(symbol):
        addresses = symbols.get(symbol, ())
        ac.require(len(addresses) == 1, f"{path}: expected one entry for {symbol}")
        return next(iter(addresses))

    def decode_call(site):
        fix = 1 if isa == "x86_64" else 0
        return call_target(read, isa, site + fix, CALL_KIND[isa])

    bases = symbols.get(APP, set()) | symbols.get("lx_" + APP, set())
    if os_name == "macos":
        delta = obj.functions[APP].offset - obj.functions[APP_MAIN].offset
        bases = {address(pre + APP_MAIN) + delta for pre in variants}
    ac.require(len(bases) == len(variants), f"{path}: differing app profile count")
    bindings = []
    seen = set()
    for pre in variants:
        start, first, kind = init_sites[0]
        matches = [base for base in bases if call_target(read, isa, base + start, kind)[2] == address(pre + first)]
        ac.require(len(matches) == 1, f"{path}: ambiguous app copy for {pre or 'scalar'}")
        base = matches[0]
        match_bytes(read, base, PREFIX[isa])

        def linked_sites(sites):
            for off, symbol, call_kind in sites:
                site, resume, target_addr = call_target(read, isa, base + off, call_kind)
                ac.require(target_addr == address(pre + symbol), f"{path}: {pre + symbol} call target mismatch")
                yield site, resume, target_addr

        sizes = list(linked_sites(size_sites))
        inits = list(linked_sites(init_sites))
        size_start, size_end = dispatch(read, isa, sizes)
        init_start, init_end = dispatch(read, isa, inits)
        args = SIZER_ARGS[isa]
        match_bytes(read, size_start - len(bytes.fromhex(args)), args)

        prep, overflow_exit = guard(read, isa, size_end, False)
        map_call = match_bytes(read, prep, MAP_SIZE[isa])
        _, map_resume, map_entry = decode_call(map_call)
        if os_name == "macos":
            delta = obj.functions[MAP].offset - obj.functions[APP].offset
            ac.require(map_entry == base + delta, "app map target differs from native object")
        else:
            permitted = symbols.get(MAP, set()) | symbols.get("lx_" + MAP, set())
            ac.require(map_entry in permitted, "app map target must be a linked map routine")
        shell_call = match_bytes(read, map_entry, MAP_PREFIX[isa])
        _, shell_resume, shell_entry = decode_call(shell_call)
        ac.require(shell_entry == address("lantern_shell_map"), "app map shell target mismatch")
        match_bytes(read, shell_resume, MAP_RETURN[isa])

        setup, allocation_exit = guard(read, isa, map_resume, True)
        ac.require(match_bytes(read, setup, INIT_ARGS[isa]) == init_start,
                   "initialization arguments differ from the exact allocated span")
        finish = match_bytes(read, init_end, PUBLICATION[isa])
        ac.require(overflow_exit == allocation_exit == finish, "fallback may publish a cache")
        match_bytes(read, finish, APP_RETURN[isa])

        for fork, (site, resume, entry) in zip(ac.FORKS, inits):
            indices = [i for os, p, f, i in profiles if os in (None, os_name) and p == preset and f == fork]
            ac.require(len(indices) == 1, f"{target}/{preset}/{fork}: missing or ambiguous initializer image")
            i = indices[0]
            expected = patch_local(images[i], relocs[i], isa)
            actual = read(entry, len(expected))
            ac.require(actual == expected, f"{path}: {pre}{fork} initialized body differs")
            ac.require(entry not in seen and (isa == "x86_64" or entry % 4 == 0),
                       f"{path}: overlapping or incorrectly aligned initializer entries")
            seen.add(entry)
            label = f"{target}-{preset}-{pre}{fork}"
            if output_bodies:
                (output_bodies / f"{label}.bin").write_bytes(actual)
            bindings.append(dict(fork=fork, profile="lx" if pre else "scalar", body=label,
                                 call=hex(site), resume=hex(resume), entry=hex(entry), size=len(actual),
                                 model_entry=hex(model_entry(isa, entry)),
                                 app=hex(base), map_entry=hex(map_entry), shell_entry=hex(shell_entry),
                                 publication=hex(init_end), fallback=hex(finish),
                                 sha256=hashlib.sha256(actual).hexdigest()))
    local = symbols.get(FN, set())
    ac.require(not local or local == seen, f"{path}: unexpected local initializer copy")
    return dict(binary=str(path), target=target, preset=preset,
                binary_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                executable_text_vaddr=hex(text_base), bindings=bindings)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=[f"{os}-{isa}" for isa, oses in ac.OSES.items() for os in oses])
    parser.add_argument("--build", type=Path, default=ac.ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--bodies", type=Path)
    parser.add_argument("--placement-proof", type=Path, help="write Lean witnesses for the linked entries")
    args = parser.parse_args()
    if args.bodies:
        args.bodies.mkdir(parents=True, exist_ok=True)
    reports = []
    for preset in ac.PRESETS:
        suffix = ".exe" if args.target.startswith("windows-") else ""
        path = args.build / args.target / f"lantern-{preset}{suffix}"
        reports.append(check(path, args.target, preset, args.build, args.nm, args.bodies))
    for report in reports:
        print(json.dumps(report))
    if args.placement_proof:
        write_placement_proof(args.placement_proof, args.target.split("-", 1)[1], reports)


if __name__ == "__main__":
    main()
