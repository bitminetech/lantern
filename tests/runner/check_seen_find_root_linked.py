#!/usr/bin/env python3
"""Bind SeenRoot lookups and all direct call sites in Fulu and Gloas."""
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


ROOT = "lantern_seen_find_root"
PREF = "lantern_validate_proposer_preferences_gossip"
SIDE = "lantern_validate_data_column_sidecar_gossip"
BID = "lantern_validate_execution_payload_bid_gossip"
ENV = "lantern_validate_execution_payload_envelope_gossip"
ATTR = "lantern_node_payload_attributes"


def callers(fork, isa):
    # Sizes before the 48-byte extension, with stack-relative key offsets
    # in call order. Fulu sidecars use SeenKey instead.
    extra = 16 if isa == "arm64" else 0
    result = {PREF: (192, [0])}
    if fork == "gloas":
        result.update({SIDE: (144 + extra, [16]), ENV: (224, [0, 0]),
                       BID: (352, [0, 128, 128, 128, 128, 0]), ATTR: (224 + extra, [0])})
    return result


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "fulu", name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    branches = [(8, 24, 0x0062e063), (196, 208, 0x00031063), (220, 4, 0x00029063)]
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


def wrapper(isa, local, key):
    # The stack query starts in the caller's private candidate record. Save
    # and restore its two non-key words, then map a hit back to a row pointer.
    base = {"arm64": 96, "x86_64": 32, "riscv64": 0}[isa]
    q, out = base + key, base + local
    if isa == "x86_64":
        query = (bytes.fromhex("488d7424") + bytes([q]) if q < 128 else
                 bytes.fromhex("488db424") + struct.pack("<I", q))
        dest = bytes.fromhex("488d9424") + struct.pack("<I", out)
        before = query + bytes.fromhex("488b4f6848037f60") + dest + bytes.fromhex(
            "48897a0848897210488b465848894218488b46604889422048894e5848c7466080000000")
        after = dest + bytes.fromhex(
            "488b7210488b421848894658488b422048894660488b024883f8ff740a48c1e00748034208eb0231c0")
    elif isa == "arm64":
        dest = 0x910003e2 | out << 10
        before = struct.pack("<9I", 0x910003e1 | q << 10, 0xa9462809, 0x8b090000, dest, 0xa9008440,
                             0xa945b02b, 0xa901b04b, 0xd280100b, 0xa905ac2a)
        after = struct.pack("<8I", dest, 0xa9402849, 0xf9400841, 0xa941b04b, 0xa905b02b, 0xb100053f,
                            0x8b091d40, 0x9a8003e0)
    else:
        query = struct.pack("<H", {0: 0x858a, 16: 0x080c, 128: 0x010c}[q])
        dest = struct.pack("<H", 0x10 | (out & 0x30) << 7 | (out & 0x3c0) << 1)
        before = query + bytes.fromhex("83328506033305061a95") + dest + bytes.fromhex(
            "08e60cea03b3850583b30506233c6600233076021303000823bc550423b06506")
        after = dest + bytes.fromhex(
            "0c6a033386018333060223bc650423b075068332060003338600fd530145638572009e0233856200")
    return out, before, after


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
            forks = ("fulu", "gloas")
            anchors = {f: named(prefix + f"lantern_{f}_node_import") for f in forks}
            for member in forks:
                obj = get_object(directory, preset, "", member, os_name, isa)

                def address(name):
                    if isa != "riscv64":
                        anchor = f"lantern_{member}_node_import"
                        return anchors[member] + obj.functions[name].offset - obj.functions[anchor].offset
                    owners = sorted(anchors.values()) if name in (ROOT, PREF, SIDE) else [anchors["gloas"]]
                    values = sorted(syms[name])
                    ac.require(len(values) == len(owners), f"{path}: {name} multiplicity")
                    return values[owners.index(anchors[member])]

                name = ROOT
                leaf = address(name)
                sites = []
                for caller, (local, keys) in callers(member, isa).items():
                    start = address(caller)
                    text = read(start, obj.functions[caller].size)
                    positions = slot.decoded_calls(isa, text, start, leaf)
                    ac.require(len(positions) == len(keys), f"{path}: wrong {caller} sites {positions}")
                    for off, key in zip(positions, keys):
                        out, before, after = wrapper(isa, local, key)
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
