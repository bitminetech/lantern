#!/usr/bin/env python3
"""Bind the committee cache lookup and the three query frames in each fork."""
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


ROOT = "lantern_committee_find"
KEY_SUM = "lantern_attestation_key_sum"
FORKS = ("phase0", "altair", "bellatrix", "capella", "deneb", "electra", "fulu", "gloas")


def callers(isa):
    return {"lantern_get_committee_count_per_slot": (96, 0),
            "lantern_get_beacon_committee": (176, 72),
            KEY_SUM: (800 if isa == "arm64" else 832,
                      {"x86_64": 144, "arm64": 688, "riscv64": 112}[isa])}


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "fulu", name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    branches = [(8, 24, 0x0062e063), (244, 256, 0x00031063), (268, 4, 0x00029063)]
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
    # 128-byte query, eight-byte result, and saved entries pointer.
    base = {"arm64": 96, "x86_64": 32, "riscv64": 0}[isa]
    at, src = base + local, base + key
    hx = bytes.fromhex

    def word(v):
        return struct.pack("<I", v)

    if isa == "x86_64":
        query = hx("488d8c24") + word(at)
        source = hx("488d5424") + bytes([src]) if src < 128 else hx("488d9424") + word(src)
        before = source + query + hx("48c70101000000 48897108 48c7411004000000")
        for i in range(0, 96, 8):
            before += hx("488b42") + bytes([i]) if i else hx("488b02")
            before += hx("488941") + bytes([24+i])
        before += hx("488b4708 488d04c598000000 48894178 4883c718 4889b988000000 4889ce 488d9180000000")
        after = query + hx("488b9180000000 4889d0 480faf4178 48038188000000 31c9 4883faff 480f44c1")
    elif isa == "arm64":
        query = word(0x910003e9 | at << 10)
        before = word(0x910003e2 | src << 10) + query + hx("2a0080d2 2a0500a9 8a0080d2 2a0900f9")
        for i in range(6):
            before += word(0xa9402c4a | i << 16) + word(0xa901ad2a + (i << 16))
        before += hx("0a0440f9 4af17dd3 4a610291 2a3d00f9 00600091 204500f9 e10309aa 22010291")
        after = query + hx("2a3d40f9 2b3148a9 60310a9b 7f0500b1 e003809a")
    else:
        query = word(0x10293 | at << 20)
        before = hx({0: "0a86", 72: "b000", 112: "9018"}[src]) + query
        before += hx("0543 23b06200 23b4b200 1143 23b86200")
        for i in range(0, 96, 8):
            pos = 24+i
            before += word(0x63303 | i << 20) + word(0x62b023 | (pos & 31) << 7 | (pos >> 5) << 25)
        before += hx("03338500 0e03 13038309 23bc6206 6105 23b4a208 9685 13860208")
        after = query + hx("03b38207 83b30208 03be8208 33037302 33056e00 8503 b3337000 b3037040 33757500")
    return at+128, before, after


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
            forks = FORKS
            anchors = {f: named(prefix + f"lantern_{f}_node_import") for f in forks}
            for member in forks:
                obj = get_object(directory, preset, "", member, os_name, isa)

                def address(name):
                    if isa != "riscv64":
                        anchor = f"lantern_{member}_node_import"
                        return anchors[member] + obj.functions[name].offset - obj.functions[anchor].offset
                    if name not in (ROOT, KEY_SUM):
                        return named(f"lantern_{member}_" + name.removeprefix("lantern_"))
                    owners = sorted(anchors.values())
                    values = sorted(syms[name])
                    ac.require(len(values) == len(owners), f"{path}: {name} multiplicity")
                    return values[owners.index(anchors[member])]

                name = ROOT
                leaf = address(name)
                sites = []
                for caller, (local, key) in callers(isa).items():
                    start = address(caller)
                    text = read(start, obj.functions[caller].size)
                    positions = slot.decoded_calls(isa, text, start, leaf)
                    ac.require(len(positions) == 1, f"{path}: wrong {caller} sites {positions}")
                    for off in positions:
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
