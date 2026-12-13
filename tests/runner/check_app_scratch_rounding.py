#!/usr/bin/env python3
"""Bind the app's scratch rounding, allocation call, and anchor bound to each app executable."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

import artifact_common as ac
from check_deposit_tree_root_linked import relocation_disp, signed
from check_get_seed_linked import signed_call
from check_sha256_short_linked import symbol_addresses
from check_zero_linked import TARGETS, executable_mappings

ALLOCATION = "lantern_app_alloc"
START = "lantern_app_start"

# Only the relocation-free arithmetic and argument setup are fixed here.
ROUND = {
    "x86_64": "4f8d3424 4981c607000004 4983e6f8",
    "arm64": "b7fa7fd3 090080d2 0980a0f2 f702098b f71e0091 f7f27d92",
    "riscv64": "939a1900 b7020004 969a 9d0a 93fa8aff",
}
PASS_SCRATCH = {
    "x86_64": "bf78080000 4c89f6",
    "arm64": "000f81d2 e10317aa",
    "riscv64": "0565 13058587 d685",
}
ANCHOR_LIMIT = {
    "x86_64": "48b8 ffffff5455555555 4939c4",
    "arm64": "e9ff9fd2 e99faaf2 a9aacaf2 a9aaeaf2 bf0209eb",
    "riscv64": "b7525505 93825255 b202 93825255 e202 fd12",
}
# The thunk only moves the test input into the app's source register and
# returns the rounded extent, preserving the app's nonvolatile registers.
THUNK = {
    "x86_64": ("4154 4156 4989fc", "4c89f0 415e 415c c3"),
    "arm64": ("f55fbfa9 f50300aa", "e00317aa f55fc1a8 c0035fd6"),
    "riscv64": ("130101ff 23303101 23345101 93090500",
                "13850a00 83390100 833a8100 13010101 67800000"),
}


def unique(data, pattern):
    first = data.find(pattern)
    ac.require(first >= 0 and data.find(pattern, first + 1) < 0, f"missing unique {pattern.hex()}")
    return first


def guard_target(isa, read, site, bounds):
    if isa == "x86_64":
        branch = read(site, 6)
        ac.require(branch[:2] == (b"\x0f\x87" if bounds else b"\x0f\x84"),
                   "expected JA bound check or JE failed allocation")
        return site + 6 + struct.unpack_from("<i", branch, 2)[0]
    if isa == "arm64":
        word, = struct.unpack("<I", read(site, 4))
        fixed = word & 0xff00001f
        ac.require(fixed == (0x54000008 if bounds else 0xb4000000),
                   "expected B.HI bound check or CBZ failed allocation")
        return site + 4 * signed(word >> 5 & 0x7ffff, 19)
    displacement, fixed, _ = relocation_disp(isa, "R_RISCV_BRANCH", read(site, 4), 0)
    ac.require(fixed == (0x0132e063 if bounds else 0x00050063),
               "expected BLTU bound check or BEQZ failed allocation")
    return site + displacement


def bind(path, directory, os_name, isa, preset, variant, nm):
    suffix = "-lx" if variant else ""
    archive = ac.parse_archive((directory / f"liblantern-{preset}{suffix}.a").read_bytes())
    app = ac.parse_object(archive["app.o"], os_name, isa)
    start = app.functions[START]
    alloc = app.functions[ALLOCATION]
    round_body = bytes.fromhex(ROUND[isa])
    pass_args = bytes.fromhex(PASS_SCRATCH[isa])
    guard = bytes.fromhex(ANCHOR_LIMIT[isa])
    relative_round = unique(app.text[start.offset:start.offset + start.size], round_body)
    relative_call = unique(app.text[start.offset:start.offset + start.size], pass_args) + len(pass_args)
    relative_guard = unique(app.text[start.offset:start.offset + start.size], guard) + len(guard)
    ac.require(relative_guard < relative_round < relative_call, "unexpected app startup order")
    data = path.read_bytes()
    maps = list(executable_mappings(data, os_name, isa))
    names = symbol_addresses(path, nm)

    def read(address, size):
        offsets = [address - base + offset for base, extent, offset in maps
                   if base <= address and address + size <= base + extent]
        ac.require(len(offsets) == 1, f"{path}: missing executable bytes at {address:#x}")
        return ac.chunk(data, offsets[0], size)

    starts = names.get(START, set())
    if isa == "riscv64":
        ac.require(len(starts) == 1, f"{path}: missing unique {START}")
        entry, = starts
    else:
        # The exported app main symbol identifies the object even when
        # Apple ld omits local names. These targets do not relax app.o.
        main = f"{variant}lantern_app_main"
        anchors = names.get(main, set())
        ac.require(len(anchors) == 1, f"{path}: missing unique {main}")
        anchor, = anchors
        entry = anchor + start.offset - app.text_labels[main]
        ac.require(not starts or entry in starts, f"{path}: inconsistent app entry")
    code = read(entry + relative_round, len(round_body))
    ac.require(code == round_body, f"{path}: changed executable rounding")
    call = entry + relative_call
    ac.require(read(call - len(pass_args), len(pass_args)) == pass_args,
               f"{path}: rounding register not passed to the scratch allocation")
    target, _, immediate = signed_call(isa, read, call, int(isa == "x86_64"))
    targets = names.get(ALLOCATION, set())
    ac.require(not targets or target in targets, f"{path}: missing allocator symbol")
    if isa != "riscv64":
        ac.require(target == entry + alloc.offset - start.offset, f"{path}: wrong allocator placement")
    else:
        ac.require(targets == {target}, f"{path}: wrong RV64 allocator target")
    guard_site = entry + relative_guard
    ac.require(read(guard_site - len(guard), len(guard)) == guard, f"{path}: changed size bound")
    failed = guard_target(isa, read, guard_site, True)
    after_call = call + {"x86_64": 8, "arm64": 4, "riscv64": 8}[isa]
    if isa == "x86_64":
        ac.require(read(call + 5, 3) == b"\x48\x85\xc0", f"{path}: missing allocation return test")
    ac.require(guard_target(isa, read, after_call, False) == failed,
               f"{path}: bound does not fail through the allocation error path")
    before, after = map(bytes.fromhex, THUNK[isa])
    fixture = struct.pack("<Q", 0) + before + code + after
    return dict(variant=variant.rstrip("_") or "scalar", start=entry, guard=guard_site, failure=failed, round=entry + relative_round,
                bytes=code.hex(), allocate=dict(site=call, target=target, operand=immediate.hex())), fixture


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--directory", type=Path)
    parser.add_argument("--bodies", type=Path)
    parser.add_argument("--nm", default="llvm-nm")
    args = parser.parse_args()
    os_name, isa = args.target.split("-", 1)
    directory = args.directory or ac.ROOT / "build" / args.target
    suffix = ".exe" if os_name == "windows" else ""
    for preset in ac.PRESETS:
        path = directory / f"lantern-{preset}{suffix}"
        variants = ("",) if isa == "riscv64" else ("", "lx_")
        bindings = [bind(path, directory, os_name, isa, preset, variant, args.nm)
                    for variant in variants]
        records, fixtures = zip(*bindings)
        ac.require(len(set(fixtures)) == 1, f"{path}: inconsistent app arithmetic")
        fixture = fixtures[0]
        print(json.dumps(dict(path=str(path), sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                              bindings=records)))
        if args.bodies:
            args.bodies.mkdir(parents=True, exist_ok=True)
            (args.bodies / f"app-scratch-{preset}.bin").write_bytes(fixture)


if __name__ == "__main__":
    main()
