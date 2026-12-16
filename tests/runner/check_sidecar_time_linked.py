#!/usr/bin/env python3
"""Bind early sidecar time checks and both clock projections."""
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


ROOT = "lantern_sidecar_time"


def callers(fork):
    if fork == "fulu":
        return {"lantern_validate_data_column_sidecar_gossip": 1}
    return {"lantern_validate_blob_sidecar_gossip": 1}


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "deneb", name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    return code


def wrapper(isa, preset):
    # Every caller projects slot, duration, genesis, time, disparity,
    # finalized epoch and preset scale in that order. Output follows.
    scale = 32 if preset == "mainnet" else 8
    if isa == "x86_64":
        before = bytes.fromhex(
            "4889442410 488d7c2440 488b08 48890f 488b8da0010000 48894f08 488b4d10"
            "48894f10 4c896f18 488b8d80020000 48894f20 488b4d40 48894f28 48c74730")
        before += slot.u32(scale) + bytes.fromhex("488d7738")
        return 120, before, bytes.fromhex("48837c247800 0f85")
    if isa == "arm64":
        before = bytes.fromhex("e0c30191 690340f9 8ad240f9 092800a9 890a40f9 095801a9 894241f9 8a2240f9 092802a9")
        before += slot.u32(0xd2800009 | scale << 5) + bytes.fromhex("091800f9 01e00091")
        return 168, before, bytes.fromhex("e95740f9")
    before = bytes.fromhex(
        "0808 83b20c00 23305500 8332091a 23345500 83320901 23385500 233c4501"
        "83320928 23305502 83320904 23345502")
    before += bytes.fromhex("93020002" if scale == 32 else "a142") + bytes.fromhex("23385502 93058503")
    return 72, before, bytes.fromhex("a662")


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
            forks = ("deneb", "electra", "fulu")
            anchors = {f: named(prefix + f"lantern_{f}_node_import") for f in forks}
            for member in forks:
                obj = get_object(directory, preset, "", member, os_name, isa)

                def address(name):
                    if isa != "riscv64":
                        anchor = f"lantern_{member}_node_import"
                        return anchors[member] + obj.functions[name].offset - obj.functions[anchor].offset
                    if name.startswith("lantern_validate_"):
                        return named(f"lantern_{member}_" + name.removeprefix("lantern_"))
                    owners = sorted(anchors[f] for f in forks if name == ROOT or name in callers(f))
                    values = sorted(syms[name])
                    ac.require(len(values) == len(owners), f"{path}: {name} multiplicity")
                    return values[owners.index(anchors[member])]

                name = ROOT
                leaf = address(name)
                sites = []
                for caller in callers(member):
                    start = address(caller)
                    text = read(start, obj.functions[caller].size)
                    positions = slot.decoded_calls(isa, text, start, leaf)
                    ac.require(len(positions) == 1, f"{path}: wrong {caller} sites {positions}")
                    for off in positions:
                        out, before, after = wrapper(isa, preset)
                        site = start + off
                        resume = site + slot.CALL_BYTES[isa]
                        dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                        ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                                   f"{path}: wrong transfer to {name}")
                        ac.require(off >= len(before) and text[off-len(before):off] == before and
                                   read(resume, len(after)) == after, f"{path}: wrong {caller} setup")
                        if isa != "x86_64":
                            branch, = struct.unpack("<I", read(resume + len(after), 4))
                            ok = (branch & 0xff00001f == 0xb5000009 if isa == "arm64" else
                                  branch & 0x01fff07f == 0x00029063)
                            ac.require(ok, f"{path}: wrong IGNORE predicate")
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
