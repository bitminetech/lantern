#!/usr/bin/env python3
"""Bind the private builder status leaf and its call sequence in each linked profile."""

import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_active_validator_indices_link import executable_mappings
from check_get_seed_linked import function_image, profiles, sign_extend, signed_call
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses

FUNCTION = "lantern_api_builder_status"
CALLER = "lantern_api_builders_json"
ANCHOR = "lantern_node_run"
TARGETS = [f"{os_name}-{isa}" for isa, oses in ac.OSES.items() for os_name in oses]

# The signed call displacement is checked independently. These contiguous
# instructions compute state + offset + index * stride, borrow the epoch
# from the cursor, and pass the caller's aligned output slot.
ARGUMENTS = {
    "x86_64": bytes.fromhex("4889cf 480fafbd18010000 4803bd08010000 48037c2410"
                            "48893c24 488db5f0000000 488d542408"),
    "arm64": bytes.fromhex("2b3143a9 2d2140f9 402d0d9b 8002008b e00f00f9 21610091 e2830091"),
    "riscv64": bytes.fromhex("83b28a10 83b38a11 b3037302 9693 33857900 2ae0 93850a0f 3000"),
}
CALL_OFFSET = {"x86_64": 140, "arm64": 132, "riscv64": 114}
CALL_SIZE = {"x86_64": 5, "arm64": 4, "riscv64": 8}
FAILURE = {"x86_64": 0x135, "arm64": 0x134, "riscv64": 0x10e}


@cache
def object_geometry(directory, preset, profile, os_name, isa):
    obj = archive_object(directory, preset, profile, "common", os_name, isa)
    leaf = obj.functions[FUNCTION]
    caller = obj.functions[CALLER]
    entry = obj.text_labels[profile + ANCHOR]
    extent = CALL_OFFSET[isa]
    start = caller.offset + extent - len(ARGUMENTS[isa])
    ac.require(ac.chunk(obj.text, start, len(ARGUMENTS[isa])) == ARGUMENTS[isa],
               f"{directory}/{preset}/{profile}: incorrect Builder, epoch or output arguments")
    ac.require(FAILURE[isa] < caller.size, f"{CALLER}: failure exit is outside the function")
    return leaf.offset - entry, caller.offset - entry


@cache
def image(target, preset):
    body, relocations = function_image(target, preset, None, FUNCTION)
    ac.require(not relocations, f"{target}/{preset}: expected a relocation-free builder status leaf")
    return body


def checked_caller(isa, read, caller, leaf):
    site = caller + CALL_OFFSET[isa]
    argument_bytes = ARGUMENTS[isa]
    ac.require(read(site - len(argument_bytes), len(argument_bytes)) == argument_bytes,
               f"{site:#x}: linked arguments differ")
    dest, displacement, _ = signed_call(isa, read, site, int(isa == "x86_64"))
    ac.require(dest == leaf, f"{site:#x}: call reaches {dest:#x}, expected leaf at {leaf:#x}")
    resume = site + CALL_SIZE[isa]
    if isa == "x86_64":
        branch = read(resume, 14)
        ac.require(branch[:5] == bytes.fromhex("4885c00f85")
                   and branch[9:] == bytes.fromhex("488b442408"),
                   "expected test of returned RAX, JNZ, then the output load")
        failed = resume + 9 + struct.unpack_from("<i", branch, 5)[0]
    elif isa == "arm64":
        check, load = struct.unpack("<II", read(resume, 8))
        ac.require(check & 0xff00001f == 0xb5000000 and load == 0xf94013e0,
                   "expected CBNZ X0 followed by the output load")
        failed = resume + 4 * sign_extend(check >> 5 & 0x7ffff, 19)
    else:
        check, load = struct.unpack("<HH", read(resume, 4))
        ac.require(check & 0xe383 == 0xe101 and load == 0x6522,
                   "expected C.BNEZ a0 followed by the output load")
        delta = ((check >> 12 & 1) << 8 | (check >> 10 & 3) << 3 |
                 (check >> 5 & 3) << 6 | (check >> 3 & 3) << 1 |
                 (check >> 2 & 1) << 5)
        failed = resume + sign_extend(delta, 9)
    ac.require(failed == caller + FAILURE[isa], "failure branch skips to an unexpected address")
    return dict(site=site, entry=leaf, resume=resume, failure=failed, displacement=displacement,
                call_bytes=read(site, CALL_SIZE[isa]).hex())


def binding(path, directory, target, preset, nm):
    os_name, isa = target.split("-", 1)
    data = path.read_bytes()
    mappings = list(executable_mappings(data, os_name, isa))
    syms = symbol_addresses(path, nm)
    body = image(target, preset)

    def file_offset(address, size):
        offsets = [pos + address - base for base, length, pos in mappings
                   if base <= address and address + size <= base + length]
        ac.require(len(offsets) == 1, f"{path}: expected one RX mapping for {address:#x}+{size:#x}")
        return offsets[0]

    def read(address, size):
        return ac.chunk(data, file_offset(address, size), size)

    entries = []
    for profile in ("", "lx_"):
        anchors = syms.get(profile + ANCHOR)
        if not anchors:
            continue
        ac.require(len(anchors) == 1, f"{path}: ambiguous {profile}{ANCHOR}")
        anchor, = anchors
        leaf_offset, caller_offset = object_geometry(directory, preset, profile, os_name, isa)
        if target == "linux-riscv64":
            # The linked RV64 common sections carry independent alignment
            # padding. Find the private symbols even without a local symtab.
            pairs = []
            for base, length, pos in mappings:
                memory = ac.chunk(data, pos, length)
                first = memory.find(ARGUMENTS[isa])
                while first != -1:
                    candidate = base + first + len(ARGUMENTS[isa]) - CALL_OFFSET[isa]
                    try:
                        site = candidate + CALL_OFFSET[isa]
                        destination, _, _ = signed_call(isa, read, site, 0)
                        if read(destination, len(body)) == body:
                            checked_caller(isa, read, candidate, destination)
                            pairs.append((destination, candidate))
                    except (ac.ArtifactError, struct.error):
                        pass
                    first = memory.find(ARGUMENTS[isa], first + 1)
            ac.require(len(pairs) == 1, f"{path}: expected a unique linked builder status call")
            (leaf, caller), = pairs
        else:
            leaf, caller = anchor + leaf_offset, anchor + caller_offset
        ac.require(read(leaf, len(body)) == body, f"{path}: builder status body bytes differ")
        record = checked_caller(isa, read, caller, leaf)
        limit = record["failure"] + 1
        bias = 0
        if isa == "x86_64":
            ac.require(0 < leaf < limit <= 2**47, f"{path}: noncanonical linked image")
        if isa == "arm64":
            ac.require(leaf % 4 == 0 and record["resume"] % 4 == 0,
                       f"{path}: unaligned ARM64 entry or return")
        if isa == "riscv64":
            bias = 0 if leaf >= 0x80000000 else 0x80000000
            ac.require(0x80000000 <= leaf + bias < limit + bias <= 0x100000000
                       and leaf % 2 == 0 and record["resume"] % 2 == 0,
                       f"{path}: linked range does not fit the Sail instruction mapping")
        record.update(profile=profile or "scalar", caller=caller, anchor=anchor,
                      file_offset=file_offset(leaf, len(body)), modeled_bias=bias,
                      body_sha256=hashlib.sha256(body).hexdigest())
        entries.append(record)
    ac.require(entries, f"{path}: no linked Node runner anchor")
    for name, field in ((FUNCTION, "entry"), (CALLER, "caller")):
        # Mach-O drops object-local text symbols. The enclosing common object's
        # anchor and exact bytes identify both positions independently of nm.
        if name in syms:
            ac.require(syms[name] == {record[field] for record in entries},
                       f"{path}: all linked {name} entries must be bound")
    return dict(binary=path.name, target=target, preset=preset, sha256=hashlib.sha256(data).hexdigest(),
                executable_mappings=mappings, bindings=entries)


def write_placement(path, target, reports, validated_bodies):
    isa = target.split("-", 1)[1]
    namespace = FUNCTION
    arch = {"x86_64": "X86_64", "arm64": "ARM64", "riscv64": "RISCV64"}[isa]
    models = f"Lantern.Models.{arch}.{namespace}"
    proof = f"Lantern.Proofs.{arch}.{namespace}"
    lines = [
        f"import LanternProofs.{arch}.{namespace}.Placement",
        "",
    ]
    for actual in sorted(set(validated_bodies.values())):
        code = ", ".join(f"{byte:#04x}" for byte in actual)
        lines.append(f"example : ({models}.bytes0.data.toList : List UInt8) = [{code}] := by decide")
    lines.append("")
    certified = set()
    for report in reports:
        for item in report["bindings"]:
            bias = item["modeled_bias"]
            addresses = tuple(item[key] + bias for key in ("entry", "caller", "site", "resume", "failure"))
            raw = bytes.fromhex(item["call_bytes"])
            operands = struct.unpack("<II", raw) if isa == "riscv64" else (
                int.from_bytes(raw[1:] if isa == "x86_64" else raw, "little"),)
            certified.add((addresses, operands))
    for addresses, operands in sorted(certified):
        rendered = " ".join([*(f"{value:#x}" for value in addresses),
                             *(f"{word:#010x}#32" for word in operands)])
        lines.append(f"example : {proof}.linked {rendered} := by unfold {proof}.linked; decide")
    path.write_text("\n".join(lines) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--target", required=True, choices=TARGETS)
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--write-bodies", action="store_true")
    parser.add_argument("--placement-proof", type=Path)
    args = parser.parse_args()
    directory, target = args.directory.resolve(), args.target
    extension = ".exe" if target.startswith("windows-") else ""
    products = [(path, preset) for path, preset, _ in profiles(directory, target)]
    for preset in ac.PRESETS:
        for variant in ("", "-lx") if target != "linux-riscv64" else ("",):
            runner = directory / f"node-builders-{preset}{variant}{extension}"
            if runner.exists():
                products.append((runner, preset))
    reports = [binding(path, directory, target, preset, args.nm) for path, preset in products]
    for report in reports:
        print(json.dumps(report, sort_keys=True))
    if args.write_bodies or args.placement_proof:
        bodies = {}
        for preset in ac.PRESETS:
            app = next(report for report in reports if report["binary"] == f"lantern-{preset}{extension}")
            offset = app["bindings"][0]["file_offset"]
            bodies[preset] = ac.chunk((directory / app["binary"]).read_bytes(), offset, len(image(target, preset)))
            if args.write_bodies:
                (directory / f"api-builder-status-{preset}.bin").write_bytes(bodies[preset])
        if args.placement_proof:
            write_placement(args.placement_proof, target, reports, bodies)


if __name__ == "__main__":
    main()
