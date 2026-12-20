#!/usr/bin/env python3
"""Bind Store pruning bytes, entry placement, and caller transfers in linked products."""

import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_node_store_slot_linked import ANCHOR
from check_sha256_at_linked import patch_local
from check_node_store_slot_linked import decoded_calls, CALL_BYTES
from check_get_seed_linked import signed_call
from check_seen_size_linked import archive_object, SAIL_RAM_START, SAIL_RAM_END
from check_sha256_short_linked import executable_text, symbol_addresses

FN = "lantern_store_prune"
CALLER = "lantern_node_prune"


def linked_body(image, relocations, isa):
    if isa != "riscv64":
        ac.require(not relocations, "unexpected Store pruning relocations")
        return image
    result = bytearray(image)
    for site, symbol, kind in relocations:
        ac.require(symbol.startswith(".local+0x"), "unexpected external relocation in prune")
        patch_local(result, site, kind, int(symbol.split("+")[1], 16))
    ac.check_riscv_instruction_boundaries(result)
    return bytes(result)


@cache
def model_bytes(os_name, isa, preset):
    _, source, images, relocs, variants = ac.parse_lean_image(ac.lean_image_path(ac.ROOT, isa, FN), isa)
    ac.require(source == "common", "unexpected Store pruning object kind")
    indices = [i for os, p, fork, i in variants if os in (None, os_name) and p == preset and fork is None]
    ac.require(len(indices) == 1, f"{os_name}-{isa}/{preset}: missing or ambiguous proof image")
    index, = indices
    return linked_body(images[index], relocs[index], isa)


@cache
def caller_sites(directory, preset, os_name, isa):
    obj = archive_object(directory, preset, "", "common", os_name, isa)
    local = obj.functions[CALLER]
    delta = local.offset - obj.functions[ANCHOR].offset
    return delta, local.size, ac.chunk(obj.text, local.offset, 8)


def check_prune_call(isa, read, site, resume):
    # The caller passes its store and scratch buffers and tests the status
    # after marking the cached head for recomputation.
    if isa == "x86_64":
        valid = (read(site-6, 6) == bytes.fromhex("4889ef4c89f6") and
                 read(resume+11, 5) == bytes.fromhex("4885c00f85"))
    elif isa == "arm64":
        valid = (read(site-8, 8) == bytes.fromhex("e00314aae10317aa") and
                 int.from_bytes(read(resume+8, 4), "little") & 0xff00001f == 0xb5000000)
    else:
        valid = (read(site-4, 4) == bytes.fromhex("4a85d685") and
                 int.from_bytes(read(resume+14, 4), "little") & 0x1fff07f == 0x51063)
    ac.require(valid, f"missing Store prune setup or return guard at {site:#x}")


def check(directory, target, preset, binary, prefixes, nm):
    os_name, isa = target.split("-", 1)
    text_base, text = executable_text(binary, os_name, isa)
    symbols = symbol_addresses(binary, nm)
    expected = model_bytes(os_name, isa, preset)

    def read(address, length):
        return ac.chunk(text, address - text_base, length)

    bindings = []
    for prefix in prefixes:
        entries = symbols.get(prefix + FN, ())
        ac.require(len(entries) == 1, f"{binary}: missing or ambiguous {prefix}{FN} entry")
        address, = entries
        actual = read(address, len(expected))
        ac.require(actual == expected, f"{binary}: {prefix}{FN} differs from modeled bytes")
        admitted_entry = address + (SAIL_RAM_START if isa == "riscv64" else 0)
        if isa == "riscv64":
            ac.require(admitted_entry % 4 == 0 and admitted_entry + len(actual) <= SAIL_RAM_END,
                       f"{binary}: Store leaf exceeds the Sail window")
        elif isa == "arm64":
            ac.require(address % 4 == 0, f"{binary}: unaligned Store leaf")
        else:
            ac.require(address + len(actual) <= 2**47, f"{binary}: noncanonical Store leaf")
        callers = {}
        delta, size, prologue = caller_sites(directory, preset, os_name, isa)
        anchors = symbols.get(CALLER if isa == "riscv64" else prefix + ANCHOR, ())
        ac.require(len(anchors) == 1, f"{binary}: missing or ambiguous {prefix}{ANCHOR}")
        entry = next(iter(anchors)) + (0 if isa == "riscv64" else delta)
        ac.require(read(entry, len(prologue)) == prologue, f"{binary}: misplaced prune caller")
        positions = decoded_calls(isa, read(entry, size), entry, address)
        ac.require(len(positions) == 1, f"{binary}: expected one prune transfer, got {positions}")
        site = entry + positions[0]
        resume = site + CALL_BYTES[isa]
        dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
        ac.require(dest == address, f"{binary}: wrong prune destination")
        if isa == "riscv64":
            ac.require(SAIL_RAM_START <= site + SAIL_RAM_START < resume + SAIL_RAM_START < SAIL_RAM_END
                       and resume % 2 == 0, f"{binary}: caller placement outside Sail RAM")
        check_prune_call(isa, read, site, resume)
        callers[CALLER] = dict(entry=hex(entry), site=hex(site), resume=hex(resume), destination=hex(dest),
                               displacement=disp, operand=operand.hex(),
                               caller_sha256=hashlib.sha256(read(site-8, resume-site+28)).hexdigest())
        label = f"{target}-{preset}-{prefix}{FN}"
        bindings.append(dict(profile="lx" if prefix else "scalar", body=label, entry=hex(address),
                             model_entry=hex(admitted_entry), size=len(actual), sha256=hashlib.sha256(actual).hexdigest(), callers=callers))
    return dict(binary=str(binary), target=target, preset=preset, executable_text_vaddr=hex(text_base),
                binary_sha256=hashlib.sha256(binary.read_bytes()).hexdigest(), bindings=bindings)


def check_target(directory, target, nm, write_bodies=False):
    os_name, isa = target.split("-")
    ext = ".exe" if os_name == "windows" else ""
    profiles = ("", "-bls-off") if isa == "riscv64" else ("", "-bls-off", "-sha", "-bls-off-sha")
    for preset in ac.PRESETS:
        app = directory / f"lantern-{preset}{ext}"
        yield check(directory, target, preset, app, ("",) if isa == "riscv64" else ("", "lx_"), nm)
        for fork in ac.FORKS:
            for profile in profiles:
                runner = directory / f"runner-{preset}-{fork}{profile}{ext}"
                yield check(directory, target, preset, runner, ("",), nm)
        if write_bodies:
            (directory / f"store-prune-{preset}.bin").write_bytes(model_bytes(os_name, isa, preset))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target")
    parser.add_argument("--nm", default="llvm-nm")
    args = parser.parse_args()
    for record in check_target(Path("build") / args.target, args.target, args.nm, True):
        print(json.dumps(record, sort_keys=True))
