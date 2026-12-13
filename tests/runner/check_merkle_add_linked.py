#!/usr/bin/env python3
"""Check both linked initializer calls through the Merkle helper and SHA."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess

import check_sha256_short_linked as sha
from check_sha256_short_linked import ac


def check(binary, target, preset, build, nm, root=ac.ROOT, sha_root=ac.ROOT):
    os_name, isa = target.split("-", 1)
    base, text = sha.executable_text(binary, os_name, isa)
    symbols = sha.symbol_addresses(binary, nm)

    def read(address, size):
        return ac.chunk(text, address - base, size)

    def sign(x, n):
        return (x ^ (1 << (n - 1))) - (1 << (n - 1))

    def image(root, name):
        _, _, bs, rs, variants = ac.parse_lean_image(ac.lean_image_path(root, isa, name), isa)
        indices = {i for target_os, p, fork, i in variants
                   if target_os in (None, os_name) and p == preset and fork == "phase0"}
        ac.require(len(indices) == 1, f"{name}: no unique Phase0 image")
        i = indices.pop()
        return bs[i], rs[i]

    def bind(address, expected, relocs):
        got = bytearray(read(address, len(expected)))
        calls = {}
        for offset, name, kind in relocs:
            def field(width, off=offset):
                return int.from_bytes(got[off:off + width], "little")

            def restore(width, mask, off=offset):
                original = int.from_bytes(expected[off:off + width], "little")
                got[off:off + width] = ((field(width, off) & ~mask) | (original & mask)).to_bytes(width, "little")

            site = address + offset
            if kind == "rel32":
                ac.require(got[offset - 1] == 0xe8, f"{site:#x}: expected CALL rel32")
                dest = site + 4 + sign(field(4), 32)
                restore(4, 0xffffffff)
            elif kind == "call":
                word = field(4)
                ac.require(word >> 26 == 0x25, f"{site:#x}: expected BL")
                dest = site + sign(word & 0x3ffffff, 26) * 4
                restore(4, 0x3ffffff)
            elif kind == "R_RISCV_CALL_PLT":
                hi, lo = field(4), field(4, offset + 4)
                ac.require(hi & 0xfff == 0x97 and lo & 0xfffff == 0x80e7, f"{site:#x}: expected AUIPC/JALR")
                dest = (site + sign(hi >> 12, 20) * 4096 + sign(lo >> 20, 12)) & ~1
                restore(4, 0xfffff000)
                restore(4, 0xfff00000, offset + 4)
            elif kind == "R_RISCV_BRANCH":
                word = field(4)
                ac.require(word & 0x7f == 0x63, f"{site:#x}: expected branch opcode")
                imm = (word >> 31 << 12) | ((word >> 7 & 1) << 11) | ((word >> 25 & 63) << 5) | ((word >> 8 & 15) << 1)
                dest = site + sign(imm, 13)
                restore(4, 0xfe000f80)
            elif kind == "R_RISCV_RVC_BRANCH" and field(2) & 0xe003 in (0xc001, 0xe001):
                word = field(2)
                imm = ((word >> 12 & 1) << 8) | ((word >> 5 & 3) << 6) | ((word >> 2 & 1) << 5) | ((word >> 10 & 3) << 3) | ((word >> 3 & 3) << 1)
                dest = site + sign(imm, 9)
                restore(2, 0x1c7c)
            elif kind == "R_RISCV_RVC_JUMP" and field(2) & 0xe003 == 0xa001:
                word = field(2)
                imm = ((word >> 12 & 1) << 11) | ((word >> 8 & 1) << 10) | ((word >> 9 & 3) << 8) | ((word >> 6 & 1) << 7) | ((word >> 7 & 1) << 6) | ((word >> 2 & 1) << 5) | ((word >> 11 & 1) << 4) | ((word >> 3 & 7) << 1)
                dest = site + sign(imm, 12)
                restore(2, 0x1ffc)
            else:
                raise ac.ArtifactError(f"unhandled relocation {kind}")
            if name.startswith(".local+"):
                ac.require(dest == address + int(name.removeprefix(".local+"), 16),
                           f"{site:#x}: local destination differs: {dest:#x} vs {name}")
            else:
                calls[name] = (offset, dest)
        ac.require(got == expected, f"{binary}: body at {address:#x} differs from generated image")
        return calls

    caller_name = "lantern_merkle_add"
    wrapper_name = "lantern_sha256_short"
    callee_name = "crypto_sha256"
    caller_image = image(root, caller_name)
    wrapper_image = image(sha_root, wrapper_name)
    entries = symbols.get(caller_name, set())
    initializer = "lantern_phase0_initialize_beacon_state_from_eth1"
    initializer_offsets = {"x86_64": (0x2f4, 0x43c), "arm64": (0x2f0, 0x43c),
                           "riscv64": (0x2ec, 0x430)}[isa]
    if preset == "minimal":
        initializer_offsets = {"arm64": (0x274, 0x384), "riscv64": (0x2cc, 0x400)}.get(isa, initializer_offsets)


    def direct_call_target(site):
        if isa == "x86_64":
            data = read(site, 5)
            ac.require(data[0] == 0xe8, f"{site:#x}: expected initializer CALL rel32")
            return site + 5 + int.from_bytes(data[1:], "little", signed=True)
        if isa == "arm64":
            word = int.from_bytes(read(site, 4), "little")
            ac.require(word >> 26 == 0x25, f"{site:#x}: expected initializer BL")
            return site + sign(word & 0x3ffffff, 26) * 4
        data = read(site, 8)
        hi = int.from_bytes(data[:4], "little")
        lo = int.from_bytes(data[4:], "little")
        ac.require(hi & 0xfff == 0x97 and lo & 0xfffff == 0x80e7,
                   f"{site:#x}: expected initializer AUIPC/JALR")
        return (site + sign(hi >> 12, 20) * 4096 + sign(lo >> 20, 12)) & ~1


    actual_initializers = {}
    for name in (initializer, "lx_" + initializer):
        for address in symbols.get(name, ()):
            destinations = {direct_call_target(address + offset) for offset in initializer_offsets}
            ac.require(len(destinations) == 1, f"{binary}: initializer sites disagree, {name}")
            dest = next(iter(destinations))
            ac.require(dest not in actual_initializers, f"{binary}: different initializers share Merkle-add")
            actual_initializers[dest] = name

    expected_initializers = {initializer} if isa == "riscv64" else {initializer, "lx_" + initializer}
    ac.require(set(actual_initializers.values()) == expected_initializers,
               f"{binary}: missing initializer entry points")
    ac.require(not entries or entries == actual_initializers.keys(),
               f"{binary}: initializer destinations and local Merkle symbols differ")
    entries = actual_initializers.keys()
    scalar = symbols.get(callee_name, set())
    lx = symbols.get("lx_" + callee_name, set())
    ac.require(len(scalar) == 1, f"{binary}: no unique scalar SHA entry")
    results = []
    for caller in sorted(entries):
        caller_offset, wrapper = bind(caller, *caller_image).pop(wrapper_name)
        if wrappers := symbols.get(wrapper_name):
            ac.require(wrapper in wrappers, f"{binary}: unexpected wrapper target {wrapper:#x}")
        wrapper_offset, callee = bind(wrapper, *wrapper_image).pop(callee_name)
        ac.require(callee in scalar | lx, f"{binary}: unexpected crypto target {callee:#x}")
        accelerated = callee in lx
        ac.require(accelerated == actual_initializers[caller].startswith("lx_"),
                   f"{binary}: initializer resolves to the wrong SHA variant")
        crypto = sha.model_callee(root, build, target, os_name, isa, accelerated)
        ac.require(read(callee, len(crypto)) == crypto, f"{binary}: SHA body at {callee:#x} differs from {'LX object' if accelerated else 'pinned model'}")
        results.append(dict(initializer=actual_initializers.get(caller), caller=hex(caller), wrapper=hex(wrapper), crypto=hex(callee),
                            offsets=[caller_offset, wrapper_offset],
                            address_deltas=[wrapper - caller, callee - wrapper],
                            byte_counts=[len(caller_image[0]), len(wrapper_image[0]), len(crypto)],
                            accelerated=accelerated))

    return dict(binary=str(binary), target=target, preset=preset,
                sha256=hashlib.sha256(binary.read_bytes()).hexdigest(), chains=results)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--target", required=True,
                        choices=sorted(f"{o}-{i}" for i, oses in ac.OSES.items() for o in oses))
    parser.add_argument("--preset", required=True, choices=ac.PRESETS)
    parser.add_argument("--build", type=Path, default=ac.ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    args = parser.parse_args()
    try:
        print(json.dumps(check(args.binary, args.target, args.preset, args.build, args.nm)))
    except (ac.ArtifactError, OSError, KeyError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
