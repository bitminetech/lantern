#!/usr/bin/env python3
"""Bind the leaf's exact loaded bytes and fixed Gloas layout on all seven targets."""

import argparse
import hashlib
import json
from pathlib import Path
import platform
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))

import artifact_common as ac
from check_active_validator_indices_link import bitvecs, executable_mappings, uint8s, words
from check_can_builder_cover_bid_link import CALLEE, bind_body
from check_get_seed_linked import profiles
from check_sha256_short_linked import symbol_addresses

FIXED_BYTES = {"mainnet": 0x2FD740, "minimal": 0x3948}
TARGETS = sorted(f"{os_name}-{isa}" for isa, oses in ac.OSES.items() for os_name in oses)


def fixed_bytes(directory, preset, lx, nm):
    variant = "-lx" if lx else ""
    archive = directory / f"liblantern-{preset}{variant}.a"
    member = "gloas.o"
    members = subprocess.check_output(["ar", "-t", str(archive)], text=True).splitlines()
    ac.require(members.count(member) == 1, f"{archive}: expected one {member}")
    with TemporaryDirectory() as temporary:
        obj = Path(temporary) / member
        obj.write_bytes(subprocess.check_output(["ar", "-p", str(archive), member]))
        output = subprocess.check_output([nm, "--defined-only", str(obj)], text=True)
    fixed = [int(row[0], 16) for line in output.splitlines() if len(row := line.split()) == 3
             and row[1].lower() == "a" and row[2].removeprefix("_") == "BeaconState__fixed"]
    ac.require(fixed == [FIXED_BYTES[preset]], f"{archive}({member}): unexpected complete BeaconState prefix {fixed}")
    return fixed[0]


def bind_product(path, target, preset, prefixes, fixed, nm):
    os_name, isa = target.split("-", 1)
    data = path.read_bytes()
    symbols = symbol_addresses(path, nm)
    mappings = list(executable_mappings(data, os_name, isa))

    def file_offset(address, size):
        offsets = [offset + address - start for start, length, offset in mappings
                   if start <= address and address + size <= start + length]
        ac.require(len(offsets) == 1, f"{path}: ambiguous or missing executable range {address:#x}+{size:#x}")
        return offsets[0]

    def read(address, size):
        return ac.chunk(data, file_offset(address, size), size)

    bindings = []
    for prefix in prefixes:
        name = prefix + "lantern_gloas_" + CALLEE.removeprefix("lantern_")
        entries = symbols.get(name, set())
        ac.require(len(entries) == 1, f"{path}: expected one loaded definition of {name}")
        entry = next(iter(entries))
        actual, calls = bind_body(isa, os_name, preset, read, entry, CALLEE, 0)
        ac.require(not calls, f"{path}: {name} is a leaf")
        if isa != "x86_64":
            ac.require(entry % 4 == 0, f"{path}: unaligned {name}")
        fetch_size = len(actual) + (2 if isa == "riscv64" else 0)
        fetch = read(entry, fetch_size)
        record = dict(symbol=name, entry=entry, file_offset=file_offset(entry, fetch_size),
                      body_extent=len(actual), fetch_bytes=fetch.hex(),
                      body_sha256=hashlib.sha256(actual).hexdigest(),
                      state_fixed_bytes=fixed[preset, bool(prefix)])
        if isa == "riscv64":
            bias = 0 if 0x80000000 <= entry and entry + fetch_size <= 0x100000000 else 0x80000000
            sail_entry = entry + bias
            ac.require(0x80000000 <= sail_entry and sail_entry + fetch_size <= 0x100000000,
                       f"{path}: {name} cannot be placed in Sail RAM")
            record.update(sail_bias=bias, sail_entry=sail_entry)
        if isa == "x86_64":
            ac.require(entry + fetch_size <= 2**47, f"{path}: noncanonical low-half executable range")
        bindings.append(record)
    return dict(binary=str(path), sha256=hashlib.sha256(data).hexdigest(),
                target=target, preset=preset, executable_mappings=mappings, bindings=bindings)


def write_certificate(path, target, products):
    isa = target.split("-", 1)[1]
    namespace = f"Lantern.{isa.upper()}" if isa == "riscv64" else f"Lantern.Proofs.{isa.upper()}"
    lines = [f"import LanternProofs.{isa.upper()}.{CALLEE}.Equal",
             "set_option maxRecDepth 20000",
             f"open {namespace}.{CALLEE}", ""]
    reference = "Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI"
    ram = "Lantern.Proofs.RISCV64.SailData.RAMWindow"
    claims = {}
    for product in products:
        p = f"Lantern.Models.Preset.{product['preset']}"
        for record in product["bindings"]:
            extent = record["body_extent"]
            text = bytes.fromhex(record["fetch_bytes"])[:extent]
            fixed = record["state_fixed_bytes"]
            claims[f"{reference}.fixedStateBytes {p} = {fixed}"] = "decide +kernel"
            if isa == "x86_64":
                claims[f"(presetBytes {p}).data.toList = {uint8s(text)}"] = "decide +kernel"
            elif isa == "arm64":
                claims[f"(presetWords {p}).toList = {bitvecs(words(text), 32)}"] = "decide +kernel"
            else:
                entry = record["sail_entry"]
                claims[f"(List.range {extent}).map (linkedByte {p}) = {bitvecs(text, 8)}"] = "decide +kernel"
                claims[f"fetchTextBytes {p} = {len(text) + 2}"] = "decide +kernel"
                claims[f"(0x{entry:x}#64).toNat % 4 = 0 ∧ {ram} 0x{entry:x}#64 (fetchTextBytes {p})"] = (
                    f"unfold {ram}\n  decide +kernel")
    for index, (claim, proof) in enumerate(claims.items()):
        lines.extend((f"theorem pending_binding_{index} : {claim} := by\n  {proof}",
                      f"#print axioms pending_binding_{index}"))
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def check(args):
    target = args.target
    directory = args.directory or ac.ROOT / "build" / target
    has_lx = target != "linux-riscv64"
    suffix = ".exe" if target.startswith("windows-") else ""
    fixed = {(preset, lx): fixed_bytes(directory, preset, lx, args.nm)
             for preset in ac.PRESETS for lx in (False, True) if has_lx or not lx}
    products = []
    for binary, preset, _ in profiles(directory, target):
        prefixes = ("", "lx_") if has_lx and binary.name.startswith("lantern-") else ("",)
        products.append(bind_product(binary, target, preset, prefixes, fixed, args.nm))
    if args.include_direct:
        for preset in ac.PRESETS:
            for variant in ("", "-lx") if has_lx else ("",):
                binary = directory / f"pending-builder-balance-{preset}{variant}{suffix}"
                products.append(bind_product(binary, target, preset, ("lx_" if variant else "",), fixed, args.nm))
    if args.certificate:
        write_certificate(args.certificate, target, products)
    for product in products:
        print(json.dumps(product))


def run_mapped(target, reports):
    ac.require(sys.platform == "linux" and target.startswith("linux-"), "mapped execution requires Linux")
    isa = target.removeprefix("linux-")
    machine = {"x86_64": "x86_64", "arm64": "aarch64", "riscv64": "riscv64"}[isa]
    launcher = [] if platform.machine() == machine else [f"qemu-{machine}"]
    images = set()
    bindings = 0
    for report in reports:
        for line in report.read_text().splitlines():
            row = json.loads(line)
            if row["target"].split("-", 1)[1] != isa:
                continue
            for record in row["bindings"]:
                code = bytes.fromhex(record["fetch_bytes"])
                size = record["body_extent"]
                ac.require(hashlib.sha256(code[:size]).hexdigest() == record["body_sha256"],
                           f"{report}: pending builder balance body digest differs")
                images.add((row["preset"], code))
                bindings += 1
    ac.require(images, f"no executable bindings for {target}")
    with TemporaryDirectory(prefix="lantern-pending-builder-balance-") as tmp:
        text = Path(tmp) / "linked.bin"
        for preset, code in sorted(images):
            text.write_bytes(code)
            runner = ac.ROOT / "build" / target / f"pending-builder-balance-{preset}"
            runner.chmod(runner.stat().st_mode | 0o100)
            print(f"{target} {preset} loaded {hashlib.sha256(code).hexdigest()}", flush=True)
            subprocess.run([*launcher, runner, text], check=True)
    print(f"{target}: executed {len(images)} distinct mapped images from {bindings} linked bindings")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--directory", type=Path)
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--include-direct", action="store_true")
    parser.add_argument("--certificate", type=Path, help="emit kernel-checkable linked byte and Sail placement facts")
    parser.add_argument("--run-mapped", metavar="REPORT", nargs="+", type=Path,
                        help="execute each distinct bound image in the matching Linux ABI harness")
    args = parser.parse_args()
    try:
        if args.run_mapped:
            run_mapped(args.target, args.run_mapped)
        else:
            check(args)
    except (ac.ArtifactError, ValueError, OSError, KeyError, struct.error, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
