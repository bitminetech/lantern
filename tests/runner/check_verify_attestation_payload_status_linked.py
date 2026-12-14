#!/usr/bin/env python3
"""Bind the Gloas payload check and both resolved-node gossip calls."""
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


ROOT = "lantern_verify_attestation_payload_status"
SINGLE = "lantern_validate_beacon_attestation_gossip"
AGG = "lantern_validate_beacon_aggregate_and_proof_gossip"
# Store and data arguments, saved node index, nodes offset (264), stride (576 or 328),
# aligned result in the old index slot, then the validation outcome reload.
SETUP = {
    ("x86_64", SINGLE): (64, "4889ef498d742410488b5424404c69da400200004c039f080100004a8d3c1f488d542440", "488b442440"),
    ("x86_64", AGG): (88, "4889ef488b7424104883c618488b5424584c69da400200004c039f080100004a8d3c1f488d542458", "488b442458"),
    ("arm64", SINGLE): (112, "e00314aaa1420091e23b40f9108440f91000108b114880d24040119be2c30191", "e03b40f9"),
    ("arm64", AGG): (144, "e00314aa41630091e24b40f9108440f91000108b114880d24040119be2430291", "e04b40f9"),
    ("riscv64", SINGLE): (16, "4a85938509014266033885102a9893080024b3081603330518011008", "4265"),
    ("riscv64", AGG): (48, "4a8593058c014276033885102a9893080024b3081603330518011018", "4275"),
}


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "gloas", name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    branches = [(4, 56, 0x00028063),
                (16, 80, 0x00730063),
                (24, 56, 0x00729063),
                (32, 68, 0x00030063),
                (44, 68, 0x00730063),
                (52, 80, 0x00730063)]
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


def wrapper(caller, isa, preset):
    offset, before, after = SETUP[isa, caller]
    if preset == "minimal":
        main, small = {"x86_64": ("4c69da40020000", "4c69da48010000"),
                       "arm64": ("114880d2", "112980d2"),
                       "riscv64": ("93080024", "93088014")}[isa]
        ac.require(before.count(main) == 1, "missing node stride")
        before = before.replace(main, small)
    return offset, bytes.fromhex(before), bytes.fromhex(after)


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
            obj = get_object(directory, preset, "", "gloas", os_name, isa)
            anchor = "lantern_gloas_node_import"
            base = named(prefix + anchor) - obj.functions[anchor].offset
            leaf = named(ROOT) if isa == "riscv64" else base + obj.functions[ROOT].offset
            name = ROOT
            sites = []
            for caller in (SINGLE, AGG):
                start = named(prefix + caller.replace("lantern_", "lantern_gloas_", 1))
                text = read(start, obj.functions[caller].size)
                out, before, after = wrapper(caller, isa, preset)
                positions = slot.decoded_calls(isa, text, start, leaf)
                ac.require(len(positions) == 1, f"{path}: wrong {caller} transfers {positions}")
                off = positions[0]
                site = start + off
                resume = site + slot.CALL_BYTES[isa]
                dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                           f"{path}: wrong transfer to {name}")
                ac.require(off >= len(before) and text[off-len(before):off] == before,
                           f"{path}: wrong {caller} setup {text[off-len(before):off].hex()}")
                ac.require(read(resume, len(after)) == after, f"{path}: wrong result reload")
                sites.append(dict(caller=caller, entry=start, site=site, resume=resume,
                                  displacement=disp, operand=operand.hex(), output_offset=out))
            profile = "lx" if prefix or accelerated else "scalar"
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
            entries.append(dict(name=name, profile=profile, address=leaf, bias=bias, calls=sites, member="gloas",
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
