#!/usr/bin/env python3
"""Bind the empty Seen constructor and its three direct callers."""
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


FN = "lantern_seen_init"
APP = "lantern_app_start"
NODE = "lantern_node_run"
COPY = "lantern_seen_copy"
# The argument setup and the conditional transfer on nonzero status.
SETUP = {
    "x86_64": {
        NODE: ("488b542420488911488d7c24304889ce", "4885c00f855f020000"),
        COPY: ("4889ef4c89e6", "4885c00f85d2000000"),
        APP: ("488dbb480e0000488bb3c8080000", "4885c00f8519020000"),
    },
    "arm64": {
        NODE: ("1b030b8b6a0300f9e0c30191e1031baa", "200d00b5"),
        COPY: ("e00314aae10315aa", "e00600b5"),
        APP: ("60223991616644f9", "e00d00b5"),
    },
    "riscv64": {
        NODE: ("b30c5b0023b06c000808e685", "63190514"),
        COPY: ("4a85ce85", "71e5"),
        APP: ("85689388888ca69883b50800", "63160524"),
    },
}


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, None, name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    branches = [(i, 268) for i in (8, 64, 76, 92, 104, 116, 128, 140, 148)] + [(20, 32), (240, 260)]
    expected = [(i, f".local+0x{to:x}", "R_RISCV_BRANCH") for i, to in branches]
    expected.append((28, ".local+0x14", "R_RISCV_JAL"))
    ac.require(relocs == sorted(expected), f"{name}: unexpected local transfers")
    data = bytearray(code)
    ac.require(struct.unpack_from("<I", code, 28)[0] == 0x6f, "expected unrelocated JAL x0")
    struct.pack_into("<I", data, 28, 0xff9ff06f)  # j -8
    for i, to in branches:
        op, = struct.unpack_from("<I", code, i)
        ac.require(op & 0xfe000fff == 0x63,
                   f"{name}: expected unrelocated B-type instruction at {i}")
        delta = to - i
        bits = (((delta >> 12) & 1) << 31 | ((delta >> 5) & 63) << 25 |
                ((delta >> 1) & 15) << 8 | ((delta >> 11) & 1) << 7)
        struct.pack_into("<I", data, i, op | bits)
    ac.check_riscv_instruction_boundaries(data)
    return bytes(data)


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
            leaf = named(prefix + FN)
            calls = []
            for caller in ([NODE, COPY, APP] if app else [NODE, COPY]):
                member = "app" if caller == APP else "common"
                obj = get_object(directory, preset, prefix if caller == APP else "", member, os_name, isa)
                symbol = obj.functions[caller]
                if caller == APP and os_name == "macos":
                    # app_start is local to app_main. The two copies have the same
                    # local name and some Mach-O linkers omit it from the symtab.
                    start = named(prefix + "lantern_app_main") + symbol.offset - obj.functions["lantern_app_main"].offset
                    ac.require(read(start, 8) == ac.chunk(obj.text, symbol.offset, 8),
                               f"{path}: wrong app_start placement")
                elif caller == APP:
                    hits = [addr for addr in syms.get(caller, ())
                            if slot.decoded_calls(isa, read(addr, symbol.size), addr, leaf)]
                    ac.require(len(hits) == 1, f"{path}: expected one app_start for {prefix}{FN}")
                    start, = hits
                else:
                    start = named(prefix + caller)
                text = read(start, symbol.size)
                sites = slot.decoded_calls(isa, text, start, leaf)
                ac.require(len(sites) == 1, f"{path}: expected one {prefix}{caller} call, found {sites}")
                site = start + sites[0]
                resume = site + slot.CALL_BYTES[isa]
                before, after = map(bytes.fromhex, SETUP[isa][caller])
                dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                ac.require(dest == leaf and read(site-len(before), len(before)) == before and
                           read(resume, len(after)) == after, f"{path}: wrong {prefix}{caller} setup or return")
                ac.require(isa != "riscv64" or (site + disp) % 2 == 0, "odd JALR address")
                calls.append(dict(caller=caller, entry=start, site=site, resume=resume,
                                  displacement=disp, operand=operand.hex()))
            profile = "lx" if prefix or accelerated else "scalar"
            body = image(target, preset, FN)
            ac.require(read(leaf, len(body)) == body, f"{path}: {prefix}{FN} bytes differ")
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
                stem = FN.removeprefix("lantern_").replace("_", "-")
                (directory / f"{stem}-{preset}-{profile}.bin").write_bytes(body)
            entries.append(dict(name=FN, profile=profile, address=leaf, bias=bias, calls=calls,
                                body_sha256=hashlib.sha256(body).hexdigest()))
        for name in (FN,):
            if name in syms:
                ac.require({x["address"] for x in entries if x["name"] == name} == (syms[name] | set(syms.get("lx_" + name, ()))),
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
