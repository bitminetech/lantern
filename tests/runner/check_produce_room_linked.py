#!/usr/bin/env python3
"""Bind all producer capacity checks, including their two argument pointers."""
import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
import check_node_store_slot_linked as slot
from check_get_seed_linked import function_image, patched_branch, profiles, signed_call
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses


ROOM = "lantern_produce_room"
ATTEST = "lantern_produce_attestations"
RECORDS = "lantern_produce_records"
SLASH = "lantern_produce_attester_slashings"
BLOCK_CALLS = {"phase0": 1, "altair": 1, "bellatrix": 3, "capella": 2,
               "deneb": 4, "electra": 5, "fulu": 5, "gloas": 7}

# ByteList-relative cursor, count and two pointers in each caller frame.
# The records and slashings frames use the same local offsets.
SETUP = {
    "arm64": ("000017cbe0071ca9e1030791e00317aa", "000017cbe00709a9e1430291e00317aa",
              "000017cbe00706a9e1830191e00317aa"),
    "x86_64": ("4c29f74889bc24800100004889b42488010000488db424800100004c89f7",
               "4c29f748897c24404889742448488d7424404c89f7",
               "4c29f748897c24204889742428488d7424204c89f7"),
    "riscv64": ("33055541aaf2aef68c125685", "330555412af02ef40c105685", "330555412ae02ee48a855685"),
}


@cache
def linked_body(target, preset, fork, name):
    body, relocs = function_image(target, preset, fork, name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return body
    ac.require(relocs == [(20, ".local+0x1e", "R_RISCV_BRANCH"),
                          (24, ".local+0x1e", "R_RISCV_BRANCH")], f"{name}: branch targets")
    code = bytearray(body)
    patched_branch(code, 20, 30)
    patched_branch(code, 24, 30)
    ac.check_riscv_instruction_boundaries(code)
    return bytes(code)


def transfer(isa, fork, name, caller, start, text, leaf, read):
    index = 1 if caller == ATTEST else 2 if caller in (RECORDS, SLASH) else 0
    before = bytes.fromhex(SETUP[isa][index])
    positions = slot.decoded_calls(isa, text, start, leaf)
    expected = {RECORDS: 1, SLASH: 2, ATTEST: 2}.get(caller, BLOCK_CALLS[fork])
    ac.require(len(positions) == expected, f"{fork}/{caller}: expected {expected} calls, got {len(positions)}")
    sites = []
    for off in positions:
        site = start + off
        resume = site + slot.CALL_BYTES[isa]
        dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
        ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                   f"{name}: wrong transfer")
        ac.require(off >= len(before) and text[off-len(before):off] == before and
                   resume + 4 <= start + len(text),
                   f"{name}: argument setup mismatch at {site:#x}")
        sites.append(dict(caller=caller, entry=start, site=site, resume=resume,
                          displacement=disp, operand=operand.hex()))
    return sites


def anchor(fork):
    return f"lantern_{fork}_node_produce_block"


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
            forks = ac.FORKS
            addresses = sorted(named(prefix + anchor(f)) for f in forks)
            for fork in forks:
                key = anchor(fork)
                base = named(prefix + key)
                obj = get_object(directory, preset, "", fork, os_name, isa)

                def address(sym):
                    if sym == key:
                        return base
                    if isa != "riscv64":
                        return base + obj.functions[sym].offset - obj.functions[key].offset
                    # RISC-V relaxation moves individual local labels. Pair
                    # each occurrence with the producer in the same fork.
                    values = sorted(syms.get(sym, ()))
                    ac.require(len(values) == len(addresses), f"{path}: {sym} multiplicity")
                    return values[addresses.index(base)]

                name = ROOM
                leaf = address(name)
                sites = []
                for caller in (key, ATTEST, RECORDS, SLASH):
                    start = address(caller)
                    text = read(start, obj.functions[caller].size)
                    sites.extend(transfer(isa, fork, name, caller, start, text, leaf, read))
                profile = "lx" if prefix or accelerated else "scalar"
                body = linked_body(target, preset, fork, name)
                ac.require(body == linked_body(target, preset, "phase0", name),
                           f"{name}: fork-dependent instructions")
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
                    stem = "produce-room"
                    (directory / f"{stem}-{preset}-{profile}.bin").write_bytes(body)
                entries.append(dict(name=name, fork=fork, profile=profile, address=leaf, bias=bias, calls=sites,
                                    body_sha256=hashlib.sha256(body).hexdigest()))
        for name in (ROOM,):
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
