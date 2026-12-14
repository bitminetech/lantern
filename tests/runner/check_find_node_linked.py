#!/usr/bin/env python3
"""Bind newest-first block lookups and their callers across all forks."""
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


ROOT = "lantern_find_node"
def callers(fork, isa):
    # Query offset from SP and number of calls per caller.
    arm, rv = isa == "arm64", isa == "riscv64"
    local = 96 if arm else 0 if rv else 32
    small = 16 if arm else 0
    result = {
        "get_checkpoint_block": (small + 32, 1),
        "block_lookup": (small + 96, 1),
        "weight": (local, 1),
        "filter_tree": (local + (16 if rv else 32), 1),
        "weights": (local + (16 if rv else 32), 1),
        "validate_attestation": (local, 2),
        "on_block": (128 if arm else local + (336 if fork == "gloas" else 304) + (0 if rv else 16), 2),
    }
    if fork == "gloas":
        result.update(should_extend_payload=(local, 1), node_publish_check=(local + 208, 1),
                      notify_ptc_messages=(local, 1), on_payload_attestation_message=(local + 16, 1),
                      on_execution_payload_envelope=(local, 1))
    return {"lantern_" + key: value for key, value in result.items()}


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "fulu", name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    branches = [(16, 32, 0x0062e063), (92, 104, 0x00031063), (116, 12, 0x00029063)]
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


def wrapper(isa, q, preset):
    # Read Store.blocks (+264), copy the key, count, signed step and offset
    # of the newest row. Map a found distance to count - 1 - distance.
    stride = 576 if preset == "mainnet" else 328
    if isa == "x86_64":
        def stack(op, reg, d):
            return (bytes((0x48, op, (reg << 3) | (0x44 if d < 128 else 0x84), 0x24))
                    + d.to_bytes(1 if d < 128 else 4, "little"))

        before = (stack(0x8d, 2, q) + bytes.fromhex(
            "f30f6f06 f30f6f4e10 f30f7f02 f30f7f4a10 4889d6 488d5638 "
            "488b8f10010000 4803bf08010000 48894e20 48c74628") +
            struct.pack("<i", -stride) + bytes.fromhex("31c0 4883e901 480f42c8 4869c9") +
            struct.pack("<I", stride) + bytes.fromhex("48894e30"))
        after = (stack(0x8b, 0, q+56) + stack(0x8b, 1, q+32) +
                 bytes.fromhex("48ffc9 4829c1 4883f8ff 480f45c1"))
    elif isa == "arm64":
        before = struct.pack("<16I", 0x910003e2 | q << 10, 0xa9404430, 0xa9004450, 0xa9414430,
                             0xa9014450, 0xaa0203e1, 0x9100e022, 0xa950a809, 0x8b090000,
                             0xd280000b | stride << 5, 0xcb0b03e9, 0xa902242a, 0xf100054a,
                             0x9a9f214a, 0x9b0b7d4a, 0xf900182a)
        after = struct.pack("<6I", 0xf94003e0 | (q+56) << 7, 0xf94003e9 | (q+32) << 7,
                            0xd1000529, 0xb100041f, 0xcb000129, 0x9a890000)
    else:
        # The stack offsets are multiples of sixteen, so C.ADDI4SPN
        # and C.LDSP have no other low immediate bits to encode here.
        init = 0x860a if q == 0 else 0x10 | (q & 48) << 7 | (q & 960) << 1

        def load(reg, off):
            return 0x6002 | reg << 7 | (off & 24) << 2 | (off & 32) << 7 | (off & 448) >> 4

        before = struct.pack("<H8IH3IH8I", init, 0x0005b803, 0x0085b883, 0x01063023, 0x01163423,
                             0x0105b803, 0x0185b883, 0x01063823, 0x01163c23, 0x85b2, 0x03858613,
                             0x10853283, 0x11053303, 0x9516, 0x393 | stride << 20, 0x407002b3,
                             0x0265b023, 0x0255b423, 0x006032b3, 0x40530333, 0x02730333, 0x0265b823)
        after = struct.pack("<3HIHI", load(10, q+56), load(5, q+32), 0x537d, 0x00650563, 0x12fd, 0x40a28533)
    return q+56, before, after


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
            forks = ac.FORKS
            anchors = {f: named(prefix + f"lantern_{f}_node_import") for f in forks}
            for member in forks:
                obj = get_object(directory, preset, "", member, os_name, isa)

                def address(name):
                    if isa != "riscv64":
                        anchor = f"lantern_{member}_node_import"
                        return anchors[member] + obj.functions[name].offset - obj.functions[anchor].offset
                    owners = sorted(anchors[f] for f in forks if name == ROOT or name in callers(f, isa) or name == "lantern_node_publish_check")
                    values = sorted(syms[name])
                    ac.require(len(values) == len(owners), f"{path}: {name} multiplicity")
                    return values[owners.index(anchors[member])]

                name = ROOT
                leaf = address(name)
                sites = []
                for caller, (q, count) in callers(member, isa).items():
                    start = address(caller)
                    text = read(start, obj.functions[caller].size)
                    positions = slot.decoded_calls(isa, text, start, leaf)
                    ac.require(len(positions) == count, f"{path}: wrong {caller} sites {positions}")
                    for off in positions:
                        out, before, after = wrapper(isa, q, preset)
                        site = start + off
                        resume = site + slot.CALL_BYTES[isa]
                        dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                        ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                                   f"{path}: wrong transfer to {name}")
                        ac.require(off >= len(before) and text[off-len(before):off] == before and
                                   read(resume, len(after)) == after, f"{path}: wrong {caller} setup")
                        sites.append(dict(caller=caller, entry=start, site=site, resume=resume,
                                          displacement=disp, operand=operand.hex(), output_offset=out))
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
