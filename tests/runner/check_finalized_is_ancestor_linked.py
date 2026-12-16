#!/usr/bin/env python3
"""Bind all finalized ancestor calls to Store.finalized_checkpoint and a separate flag."""
import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
import check_node_store_slot_linked as slot
from check_sha256_at_linked import patch_local
from check_get_seed_linked import function_image, profiles, signed_call
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses


ROOT = "lantern_finalized_is_ancestor"


def callers(fork):
    names = ["lantern_validate_beacon_attestation_gossip",
             "lantern_validate_beacon_aggregate_and_proof_gossip",
             "lantern_validate_beacon_block_gossip"]
    if fork in ("bellatrix", "capella", "deneb", "electra", "fulu"):
        names.append("lantern_validate_blinded_block_gossip")
    if fork in ("deneb", "electra", "fulu"):
        names.append("lantern_header_checks")
    return names


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "phase0", name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    edges = [(12, 68), (48, 76), (56, 36)]
    ac.require(relocs == [(off, f".local+{to:#x}", "R_RISCV_BRANCH") for off, to in edges],
               f"{name}: wrong local branches")
    code = bytearray(code)
    for off, to in edges:
        patch_local(code, off, "R_RISCV_BRANCH", to)
    ac.check_riscv_instruction_boundaries(code)
    return bytes(code)


def wrapper(isa, caller, member, resume, read):
    # Output reuses the expired block lookup scratch area in each frame.
    # Layouts are attestation, single attestation, aggregate, block, Gloas block and header.
    header = caller == "lantern_header_checks"
    if header:
        index = 5
    elif "block" in caller:
        index = 4 if member == "gloas" else 3
    elif "aggregate" in caller:
        index = 2
    else:
        index = int(member in ("electra", "fulu", "gloas"))
    if isa == "x86_64":
        out = (144, 128, 240, 160, 144, 32)[index]
        node = (64, 64, 88, 24, 24, 24)[index]
        before = bytes.fromhex("4889ef488d7424") + bytes([node]) + bytes.fromhex("488d5540")
        if header:
            ac.require(read(resume, 4) == bytes.fromhex("4885c075"), "expected test and jne")
            ac.require(read(resume + 5, 8) == bytes.fromhex("488b5424204885d2"), "wrong header flag")
            return out, before + bytes.fromhex("488d4c2420")
        before += bytes.fromhex("488d8c24") + slot.u32(out)
        ac.require(read(resume, 9) == bytes.fromhex("488b4c24204885c074"), "expected test of returned status")
        jump = read(resume + 9, 1)[0]
        ac.require(jump in (11, 14, 15, 18), "unexpected success displacement")
        after = bytes.fromhex("488b9424") + slot.u32(out) + bytes.fromhex("4885d2")
        offset = 10 + jump
    elif isa == "arm64":
        out = (192, 176, 288, 208, 192, 32)[index]
        node = (112, 112, 144, 216, 200, 24)[index]
        before = bytes.fromhex("e00314aa")
        if index in (3, 4):
            before += slot.u32(0xf90003fc | (node // 8) << 10)
        before += slot.u32(0x910003e1 | node << 10) + bytes.fromhex("82020191")
        before += slot.u32(0x910003e3 | out << 10)
        if header:
            ac.require(int.from_bytes(read(resume, 4), "little") & 0xff00001f == 0xb5000000,
                       "expected cbnz x0")
            ac.require(read(resume + 4, 4) == bytes.fromhex("e11340f9"), "wrong header flag")
            return out, before
        ac.require(read(resume, 4) == bytes.fromhex("a00000b4"), "expected cbz x0, +20")
        offset, after = 20, slot.u32(0xf94003e1 | (out // 8) << 10)
    else:
        out = (96, 80, 192, 112, 96, 16)[index]
        ptr = ("0c08", "0c08", "0c18", "eafcac18", "eaf4ac10", "2c00")[index]
        dest = ("9410", "9408", "9401", "9418", "9410", "1408")[index]
        before = bytes.fromhex("4a85" + ptr + "13060904" + dest)
        if header:
            ac.require(int.from_bytes(read(resume, 2), "little") & 0xe383 == 0xe101, "expected c.bnez a0")
            ac.require(read(resume + 2, 2) == bytes.fromhex("c265"), "wrong header flag")
            return out, before
        half = int.from_bytes(read(resume, 2), "little")
        ac.require(half & 0xe383 == 0xc101, "expected c.beqz a0")
        offset = ((half >> 12 & 1) << 8 | (half >> 10 & 3) << 3 | (half >> 5 & 3) << 6 |
                  (half >> 3 & 3) << 1 | (half >> 2 & 1) << 5)
        ac.require(offset in (14, 16), "unexpected success displacement")
        after = bytes.fromhex(("8675", "c665", "8e65", "c675", "8675")[index])
    ac.require(read(resume + offset, len(after)) == after, "wrong checkpoint flag load")
    return out, before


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
                        site = start + off
                        resume = site + slot.CALL_BYTES[isa]
                        dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                        ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                                   f"{path}: wrong transfer to {name}")
                        out, before = wrapper(isa, caller, member, resume, read)
                        ac.require(off >= len(before) and text[off-len(before):off] == before,
                                   f"{path}: wrong {member} {caller} setup")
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
