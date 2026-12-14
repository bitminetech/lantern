#!/usr/bin/env python3
"""Bind both public-key lookups and all their caller frames in each fork."""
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


VALIDATOR = "lantern_find_pubkey"
BUILDER = "lantern_builder_find"
ONBOARD = "lantern_onboard_builders_from_pending_deposits"


def callers(fork):
    # Local space before the query and exact call count.
    rows = {}
    if fork not in ("fulu", "gloas"):
        rows["lantern_apply_deposit"] = (208 if fork == "electra" else 16, 1)
    if fork in ("electra", "fulu", "gloas"):
        rows.update(lantern_apply_pending_deposit=(16, 1), lantern_process_pending_deposits=(240, 1),
                    lantern_process_withdrawal_request=(80, 1), lantern_is_valid_switch_to_compounding_request=(16, 1),
                    lantern_process_consolidation_request=(48, 3))
    result = {VALIDATOR: rows}
    if fork == "gloas":
        rows[ONBOARD] = (32, 1)
        result[BUILDER] = {ONBOARD: (32, 1), "lantern_process_builder_deposit_request": (16, 1),
                           "lantern_process_builder_exit_request": (16, 1)}
    return result


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "gloas" if name == BUILDER else "phase0", name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    branches = [(8, 24, 0x0062e063), (116, 128, 0x00031063), (140, 4, 0x00029063)]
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


def wrapper(isa, preset, name, local):
    # PartRef offsets in BeaconState, row strides and post-prologue stack layout.
    field, stride = ((0x29c4f8 if preset == "mainnet" else 0x2978, 96) if name == BUILDER else
                     (0x80128 if preset == "mainnet" else 0x1128, 128))
    q = local + {"x86_64": 32, "arm64": 96, "riscv64": 0}[isa]
    out = q + 64

    def word(x):
        return struct.pack("<I", x)

    def half(x):
        return struct.pack("<H", x)

    if isa == "x86_64":
        def stack(op, reg, off):
            mode = 0x44 if off < 128 else 0x84
            return bytes((0x48, op, mode | reg << 3, 0x24)) + (bytes([off]) if off < 128 else word(off))

        b = bytes.fromhex("488b97") + word(field + 8) + bytes.fromhex("488b8f") + word(field)
        b += bytes.fromhex("4801f94889cf") + stack(0x89, 2, q + 48) + stack(0xc7, 0, q + 56) + word(stride)
        for j in range(0, 48, 8):
            b += (bytes.fromhex("488b06") if not j else bytes((0x48, 0x8b, 0x46, j))) + stack(0x89, 0, q + j)
        return out, b + stack(0x8d, 6, q) + stack(0x8d, 2, out), stack(0x8b, 0, out)

    if isa == "arm64":
        def load(reg, off):
            if off < 32768:
                return word(0xf9400000 | off << 7 | reg)
            return (word(0xd2800010 | (off & 65535) << 5) + word(0xf2a00010 | (off >> 16) << 5) +
                    word(0xf8706800 | reg))

        b = load(9, field) + load(10, field + 8) + word(0x8b090009) + word(0xaa0903e0)
        b += word(0xd280000b | stride << 5) + word(0x910003e2 | q << 10) + word(0xa9032c4a)
        for j in range(0, 48, 16):
            b += word(0xa9402829 | j << 12) + word(0xa9002849 | j << 12)
        return out, b + word(0xaa0203e1) + word(0x91010042), word(0xf94003e0 | out << 7)

    def load(reg, off):
        hi = (off + 2048) >> 12
        lui = half(0x6881 | hi << 2) if hi < 32 else word(0x8b7 | hi << 12)
        return lui + word(0x88893 | (off & 4095) << 20) + half(0x98aa) + word(0x8b003 | reg << 7)

    b = load(6, field + 8) + load(5, field) + half(0x92aa) + half(0x8516) + word(0x393 | stride << 20)
    b += half(0x10 | (q & 0x30) << 7 | (q & 0x3c0) << 1) + word(0x2663823) + word(0x2763c23)
    for j in range(0, 48, 8):
        b += word(0x5e283 | j << 20) + word(0x5e303 | (j + 4) << 20) + half(0x1302) + word(0x62e2b3)
        b += word(0x563023 | (j & 31) << 7 | (j >> 5) << 25)
    reload = half(0x6502 | (out & 24) << 2 | (out & 32) << 7 | (out & 448) >> 4)
    return out, b + half(0x85b2) + word(0x4060613), reload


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
            anchors = {f: named(prefix + f"lantern_{f}_node_import") for f in ac.FORKS}
            for member in ac.FORKS:
                obj = get_object(directory, preset, "", member, os_name, isa)

                def address(name):
                    if isa != "riscv64":
                        anchor = f"lantern_{member}_node_import"
                        return anchors[member] + obj.functions[name].offset - obj.functions[anchor].offset
                    owners = sorted(anchors[f] for f in ac.FORKS
                                    if any(name == n or name in rows for n, rows in callers(f).items()))
                    values = sorted(syms[name])
                    ac.require(len(values) == len(owners), f"{path}: {name} multiplicity")
                    return values[owners.index(anchors[member])]

                for name, group in callers(member).items():
                    leaf = address(name)
                    sites = []
                    for caller, (local, expected) in group.items():
                        start = address(caller)
                        text = read(start, obj.functions[caller].size)
                        out, before, after = wrapper(isa, preset, name, local)
                        positions = slot.decoded_calls(isa, text, start, leaf)
                        ac.require(len(positions) == expected, f"{path}: wrong {caller} sites {positions}")
                        for off in positions:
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
        for name in (VALIDATOR, BUILDER):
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
