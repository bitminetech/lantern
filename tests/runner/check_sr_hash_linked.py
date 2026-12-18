#!/usr/bin/env python3
"""Check each state pair hash, serial SHA body and caller adapter at its linked address."""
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
from check_sha256_short_linked import symbol_addresses

from check_sha256_at_linked import expected_sha, linked_image, write_certificates, SHA
from functools import cache
import struct

LEAF = "lantern_sr_hash"
FORKS = tuple(f for f in ac.FORKS if f != "phase0")


# Each adapter saves the output address, stages the two inputs at area+3384,
# then passes pair, length (area+3448), header (area+3360), output.
ADAPTER = {
    "x86_64": bytes.fromhex("4889d1 498d86380d0000 f30f6f07 f30f6f4f10 f30f7f00 f30f7f4810 "
                           "4883c020 f30f6f06 f30f6f4e10 f30f7f00 f30f7f4810 498d96200d0000 488d7a18 488d7258"),
    "arm64": bytes.fromhex("e30302aa e2823491 49600091 104440a9 304500a9 104441a9 304501a9 "
                          "29810091 304440a9 304500a9 304441a9 304501a9 40600091 41600191"),
    "riscv64": bytes.fromhex("b286 0566 130606d2 5696 93028601 03380500 83388500 23b00201 23b41201 "
                            "03380501 83388501 23b80201 23bc1201 93820202 03b80500 83b88500 23b00201 "
                            "23b41201 03b80501 83b88501 23b80201 23bc1201 13058601 93058605"),
}
SERIAL = "crypto_sr_sha256"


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
                branch = named(stem + "state_branch")
                origin = branch - obj.functions["lantern_state_branch"].offset
                leaf = origin + obj.functions[LEAF].offset
                if isa == "riscv64":
                    leaf = max((a for a in syms.get(LEAF, ()) if a < branch), default=0)
                    ac.require(leaf, f"{path}: missing hash entry")
                expected, relocs = function_image(target, preset, fork, LEAF)
                offsets = [at for at, name, kind in relocs if name == SERIAL]
                ac.require(len(offsets) == 1, f"{path}: missing unique serial SHA call")
                renamed = [(at, SHA if name == SERIAL else name, k) for at, name, k in relocs]
                ac.require((expected, renamed) == function_image(target, preset, "gloas", "lantern_sha256_at"),
                           f"{path}: hash body or relocation does not match the shared proof")
                code = read(leaf, len(expected))
                ac.require(code == linked_image(expected, renamed, isa, leaf, sha),
                           f"{path}: relocated hash body differs at {leaf:#x}")
                dest, delta, _ = signed_call(isa, read, leaf, offsets[0])
                ac.require(dest == sha and leaf + len(code) <= sha, f"{path}: SHA target or order")
                call = leaf + offsets[0] - int(isa == "x86_64")
                ac.require(isa == "x86_64" or (leaf % 4 == sha % 4 == 0), f"{path}: alignment")
                ac.require(isa != "x86_64" or 0 < leaf < sha < 2**47 - len(callee), f"{path}: canonical PC")
                bias = 0x80000000 if isa == "riscv64" and leaf < 0x80000000 else 0
                if isa == "riscv64":
                    ac.require(0x80000000 <= leaf+bias < sha+bias <= 0x100000000-len(callee)
                               and call+delta == sha, f"{path}: Sail RAM or JALR")
                    ac.check_riscv_instruction_boundaries(code)
                counts = {"sr_levels": 1, "sr_post": 2, "state_branch": 1}
                if fork == "gloas":
                    counts.update(sr_spine=2, sr_level=1, sr_top=2)
                else:
                    counts.update(sr_root=1)
                calls = []
                for name, count in counts.items():
                    label = "lantern_" + name
                    fn = obj.functions[label]
                    start = origin + fn.offset
                    if isa == "riscv64" and name != "state_branch":
                        start = max((a for a in syms.get(label, ()) if leaf < a < branch), default=0)
                    ac.require(leaf < start <= branch, f"{path}: missing {stem}{name}")
                    caller = read(start, fn.size)
                    sites = slot.decoded_calls(isa, caller, start, leaf)
                    ac.require(len(sites) == count, f"{path}: {stem}{name} calls at {sites}")
                    for off in sites:
                        adapter = ADAPTER[isa]
                        ac.require(off >= len(adapter) and caller[off-len(adapter):off] == adapter,
                                   f"{path}: unexpected pair adapter for {stem}{name} at {off}")
                        site = start + off
                        dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                        ac.require(dest == leaf and (isa != "riscv64" or site+disp == leaf),
                                   f"{path}: wrong state hash target")
                        calls.append(dict(caller=stem + name, entry=start, site=site, target=dest,
                                          resume=site+slot.CALL_BYTES[isa], displacement=disp,
                                          operand=operand.hex(), caller_sha256=hashlib.sha256(caller).hexdigest()))
                entries.append(dict(name=LEAF, fork=fork, profile=profile, address=leaf, bias=bias,
                                    sha=sha, sha_delta=sha-leaf, sha_bytes_sha256=hashlib.sha256(callee).hexdigest(),
                                    sha_call_bytes=read(call, slot.CALL_BYTES[isa]).hex(), wrapper_bytes=code.hex(),
                                    calls=calls, code_bytes=len(code), body_sha256=hashlib.sha256(code).hexdigest()))
                if bodies and app:
                    blob += struct.pack("<QQQQ", leaf % 4096, len(code), sha-leaf, len(callee)) + code + callee
            if bodies and app:
                (directory / f"sr-hash-{preset}-{profile}.bin").write_bytes(blob)
        for name in (LEAF,):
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
    records = check_target(args.directory, args.target, args.nm, args.write_bodies, args.all_binaries)
    if args.write_bodies:
        write_certificates(args.directory / "SrHashLinked.lean", args.target.split("-")[1], records)
    for report in records:
        print(json.dumps(report, sort_keys=True))
