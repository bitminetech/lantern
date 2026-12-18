#!/usr/bin/env python3
"""Bind the committee slice to its caller, shuffled index, both hash calls and serial SHA."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
import check_node_store_slot_linked as slot
from check_get_seed_linked import function_image, profiles, signed_call
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses, patched_body
from check_sr_hash_linked import callers, SERIAL

from check_sha256_at_linked import expected_sha, linked_image, SHA
from functools import cache
import struct

LEAF = "lantern_sha256_short"
FORKS = ac.FORKS

from check_shuffled_index_linked import shuffle_image

FN = "lantern_compute_committee"
INDEX = "lantern_compute_shuffled_index"
DISTANCE = {"arm64": 96, "riscv64": 64, "x86_64": 80}


def committee_image(isa, target, preset, fork, address, entry, read):
    image, relocs = function_image(target, preset, fork, FN)
    if isa == "riscv64":
        jumps = [(at, name) for at, name, kind in relocs if kind == "R_RISCV_JAL"]
        ac.require(jumps == [(224, ".local+0x9c"), (288, ".local+0xe8"),
                             (296, ".local+0xe8"), (304, ".local+0xe8")], "wrong committee edges")
        image = bytearray(image)
        for at, name in jumps:
            ac.require(image[at:at+4] == bytes.fromhex("6f000000"), "wrong JAL encoding")
            d = (int(name.removeprefix(".local+"), 16) - at) & 0x1fffff
            word = ((d & 0x100000) << 11) | ((d & 0x7fe) << 20) | ((d & 0x800) << 9) | (d & 0xff000)
            struct.pack_into("<I", image, at, word | 0x6f)
        relocs = [r for r in relocs if r[2] != "R_RISCV_JAL"]
    linked = linked_image(image, [(at, SHA if name == INDEX else name, kind)
                                  for at, name, kind in relocs], isa, address, entry)
    ac.require(read(address, len(linked)) == linked, f"{target}/{fork}: committee image mismatch")
    offsets = [at for at, name, _ in relocs if name == INDEX]
    ac.require(offsets == {"arm64": [180], "riscv64": [184], "x86_64": [172]}[isa],
               "unexpected shuffle call site")
    dest, delta, _ = signed_call(isa, read, address, offsets[0])
    ac.require(dest == entry and (isa != "riscv64" or address+offsets[0]+delta == entry),
               "wrong shuffle target")
    return linked, offsets[0]


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    os_name, isa = target.split("-")
    reports = []
    callee = expected_sha(directory.parent, target, os_name, isa, False)
    alias = ac.parse_object((directory / "deps/crypto-sr-sha256.o").read_bytes(), os_name, isa)
    original = ac.parse_object((directory / "deps/crypto-sha256.o").read_bytes(), os_name, isa)
    # RV64 object alignment and local branch relocations are resolved by the linker.
    # Compare the two objects before relocation and each linked body with the proof image.
    ac.require(alias.text == original.text and alias.text_labels.get(SERIAL, alias.text_labels.get("_" + SERIAL)) == 0,
               f"{target}: serial alias is not the pinned SHA implementation")
    objects = cache(archive_object)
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
        for prefix in (("", "lx_") if app and isa != "riscv64" else (("lx_" if accelerated else ""),)):
            profile = "lx" if prefix else "scalar"
            blob = bytearray()
            sha = named((prefix if app else "") + SERIAL)
            ac.require(read(sha, len(callee)) == callee, f"{path}: serial SHA bytes differ")

            for fork in FORKS:
                stem = (prefix if app else "") + "lantern_" + fork + "_"
                obj = objects(directory, preset, prefix, fork, os_name, isa)
                entry = named(stem + "compute_shuffled_index")
                leaf = entry - DISTANCE[isa]
                origin = entry - obj.functions[INDEX].offset
                if isa != "riscv64":
                    ac.require(leaf == origin + obj.functions[LEAF].offset, f"{stem}: wrong SHA placement")
                image, relocs = function_image(target, preset, fork, LEAF)
                offsets = [at for at, name, _ in relocs if name == SERIAL]
                ac.require(len(offsets) == 1, "missing serial SHA transfer")
                code = read(leaf, len(image))
                ac.require(code == patched_body(image, isa, leaf, sha), f"{stem}: wrong SHA wrapper")
                dest, delta, _ = signed_call(isa, read, leaf, offsets[0])
                ac.require(dest == sha and leaf + len(code) <= entry, f"{stem}: wrong serial SHA target")
                call = leaf + offsets[0] - int(isa == "x86_64")
                ac.require(isa == "x86_64" or (leaf % 4 == sha % 4 == 0), f"{path}: alignment")
                ac.require(isa != "x86_64" or 0 < leaf < sha < 2**47 - len(callee), f"{path}: canonical PC")
                bias = 0x80000000 if isa == "riscv64" and leaf < 0x80000000 else 0
                if isa == "riscv64":
                    ac.require(0x80000000 <= leaf+bias < sha+bias <= 0x100000000-len(callee)
                               and leaf % 8 == sha % 8 == 0 and call+delta == sha, f"{path}: Sail RAM or JALR")
                    ac.check_riscv_instruction_boundaries(code)

                linked, sites = shuffle_image(isa, target, preset, fork, entry, leaf, read)
                address = named(stem + "compute_committee")
                ac.require(address == leaf + {"arm64": 864, "riscv64": 1040, "x86_64": 832}[isa],
                           f"{stem}: unexpected committee placement")
                committee, index_site = committee_image(isa, target, preset, fork, address, entry, read)
                ac.require(entry+len(linked) <= address and address+len(committee) <= sha,
                           "overlap in committee call chain")
                inbound = callers(target, preset, fork, stem, named, syms, obj, origin, read,
                                  address, ["get_beacon_committee"])
                entries.append(dict(name=FN, fork=fork, profile=profile, address=address, bias=bias,
                                    sha=sha, sha_bytes_sha256=hashlib.sha256(callee).hexdigest(),
                                    wrapper=leaf, wrapper_sha256=hashlib.sha256(code).hexdigest(),
                                    index=entry, index_offset=index_site, hash_offsets=sites,
                                    index_sha256=hashlib.sha256(linked).hexdigest(), calls=inbound,
                                    code_bytes=len(committee), body_sha256=hashlib.sha256(committee).hexdigest()))
                if bodies and app:
                    combined = bytearray(address - leaf) + committee
                    combined[:len(code)] = code
                    combined[entry-leaf:entry-leaf+len(linked)] = linked
                    blob += struct.pack("<QQQQQ", leaf % 4096, len(combined), sha-leaf,
                                        len(callee), address-leaf)
                    blob += combined + callee
            if bodies and app:
                (directory / f"compute-committee-{preset}-{profile}.bin").write_bytes(blob)
        if FN in syms:
            ac.require({x["address"] for x in entries} == syms[FN], f"{path}: unbound {FN}")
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
