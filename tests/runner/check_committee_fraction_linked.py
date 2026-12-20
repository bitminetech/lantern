#!/usr/bin/env python3
"""Check committee fractions and all boost and reorganization threshold calls per fork."""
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


ROOT = "lantern_committee_fraction"


def callers(fork):
    result = {
        "lantern_weight": (512,),
        "lantern_weights": (512,),
        "lantern_get_proposer_head": (520, 528),
    }
    if fork == "gloas":
        result["lantern_weight"] = result["lantern_weights"] = (520, 512)
    return result


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "fulu", name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    branches = [(16, 42, 0x00079063)]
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


def adapter(isa, caller, percent, after):
    # The weights pass preserves its status slot at the start of the frame.
    # It jumps over error handling to reload the fraction on success.
    weights = caller == "lantern_weights"
    # The head threshold starts the two-word boost input. The other
    # fractions are consumed directly as scalar weights.
    threshold = percent == 520 and caller in ("lantern_weight", "lantern_weights")
    if isa == "x86_64":
        offset = 40 if weights else 32
        before = bytes.fromhex("488dbb00010000 488db3") + struct.pack("<I", percent) + bytes.fromhex("488d5424") + bytes([offset])
        valid = after[:3] == bytes.fromhex("4885c0")
        if weights:
            valid &= after[3:5] == bytes.fromhex("740a" if threshold else "7407")
            delta = 15 if threshold else 12
        else:
            valid &= after[3] == 0x75 or after[3:5] == bytes.fromhex("0f85")
            delta = 5 if after[3] == 0x75 else 9
        reload = bytes.fromhex("488b5424") + bytes([offset])
    elif isa == "arm64":
        offset = 104 if weights else 96
        before = struct.pack("<3I", 0x91040260, 0x91000261 | percent << 10, 0x910003e2 | offset << 10)
        branch = struct.unpack_from("<I", after)[0]
        valid = branch == 0xb4000060 if weights else (branch & 0xff00001f) == 0xb5000000
        delta = 12 if weights else 4
        reload = struct.pack("<I", 0xf94003e1 | (offset // 8) << 10)
    else:
        offset = 8 if weights else 0
        before = struct.pack("<IIH", 0x10048513, 0x48593 | percent << 20, 0x0030 if weights else 0x860a)
        branch = struct.unpack_from("<I", after)[0]
        if weights:
            valid = branch & 0xffff == 0xc119
            delta = 6
        else:
            delta = 4 if branch & 3 == 3 else 2
            valid = (branch & 0x01fff07f == 0x51063 if delta == 4 else branch & 0xe383 == 0xe101)
        reload = struct.pack("<H", 0x65a2 if weights else 0x6582)
    if threshold:
        reload = before[-{"x86_64": 5, "arm64": 4, "riscv64": 2}[isa]:]
    ac.require(valid and after[delta:delta+len(reload)] == reload, f"{caller}: bad status check or reload")
    return offset, before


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
                    owners = sorted(anchors[f] for f in forks if name == ROOT or name in callers(f))
                    values = sorted(syms[name])
                    ac.require(len(values) == len(owners), f"{path}: {name} multiplicity")
                    return values[owners.index(anchors[member])]

                name = ROOT
                leaf = address(name)
                sites = []
                for caller, fields in callers(member).items():
                    start = address(caller)
                    text = read(start, obj.functions[caller].size)
                    positions = slot.decoded_calls(isa, text, start, leaf)
                    ac.require(len(positions) == len(fields), f"{path}: wrong {caller} sites {positions}")
                    for off, field in zip(positions, fields):
                        site = start + off
                        resume = site + slot.CALL_BYTES[isa]
                        dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                        ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                                   f"{path}: wrong transfer to {name}")
                        out, before = adapter(isa, caller, field, text[resume-start:])
                        ac.require(off >= len(before) and text[off-len(before):off] == before, f"{path}: wrong {caller} setup")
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
