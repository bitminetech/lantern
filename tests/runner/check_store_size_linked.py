#!/usr/bin/env python3
"""Bind Store sizing bytes, entry placement, and caller transfers in linked products."""

import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_db_size_linked import call_target
from check_seen_size_linked import archive_object, SAIL_RAM_START, SAIL_RAM_END
from check_sha256_short_linked import executable_text, symbol_addresses

FN = "lantern_store_size"
APP_CALLERS = ("lantern_app_start", "lantern_app_grow")
BRANCH_SITES = (8, 28, 40, 56)
FAILURE = 68


def linked_body(image, relocations, isa):
    if isa != "riscv64":
        ac.require(not relocations, "unexpected Store size relocations")
        return image
    ac.require(relocations == [(site, ".local+0x44", "R_RISCV_BRANCH") for site in BRANCH_SITES],
               "unexpected RV64 sizing branch relocations")
    result = bytearray(image)
    for site in BRANCH_SITES:
        word, = struct.unpack_from("<I", image, site)
        displacement = FAILURE - site
        ac.require(word & 0xFE000F80 == 0 and word & 0x7F == 0x63,
                   f"expected unrelocated B-type instruction at +{site:#x}")
        word |= ((displacement >> 12 & 1) << 31) | ((displacement >> 5 & 0x3F) << 25)
        word |= ((displacement >> 1 & 0xF) << 8) | ((displacement >> 11 & 1) << 7)
        struct.pack_into("<I", result, site, word)
    return bytes(result)


@cache
def model_bytes(os_name, isa, preset):
    _, source, images, relocs, variants = ac.parse_lean_image(ac.lean_image_path(ac.ROOT, isa, FN), isa)
    ac.require(source == "common", "unexpected Store sizing object kind")
    indices = [i for os, p, fork, i in variants if os in (None, os_name) and p == preset and fork is None]
    ac.require(len(indices) == 1, f"{os_name}-{isa}/{preset}: missing or ambiguous proof image")
    index, = indices
    return linked_body(images[index], relocs[index], isa)


@cache
def caller_sites(directory, preset, prefix, os_name, isa):
    sites = {}
    members = [("common", ("lantern_store_copy",)), ("app", APP_CALLERS)]
    members.extend((fork, (f"lantern_{fork}_get_forkchoice_store",)) for fork in ac.FORKS)
    for member, names in members:
        # The shared parser indexes unprefixed common functions. The linked
        # check below decodes and validates every LX operand at the same site.
        profile = prefix if member == "app" else ""
        obj = archive_object(directory, preset, profile, member, os_name, isa)
        leaf = profile + FN
        for caller in names:
            obj_name = caller
            relocs = [(off, kind) for off, target, kind in ac.normalize_slice(obj, obj_name).relocations
                      if target.removeprefix("_") in (leaf, FN)]
            if (os_name, isa) == ("macos", "arm64") and member == "common" and not relocs:
                # The assembler resolves these same-section transfers before linking.
                sym = obj.functions[obj_name]
                destination = obj.functions.get(leaf, obj.functions.get(FN)).offset
                for off in range(0, sym.size, 4):
                    site = sym.offset + off
                    word, = struct.unpack_from("<I", obj.text, site)
                    if word >> 26 == 0x25 and call_target(
                            lambda addr, length: ac.chunk(obj.text, addr, length),
                            isa, site, "call")[2] == destination:
                        relocs.append((off, "call"))
            ac.require(len(relocs) == 1, f"{directory}/{preset}/{prefix}{caller}: expected one sizing call")
            offset, kind = relocs[0]
            anchor = None
            if os_name == "macos" and member == "app":
                # Xcode omits local code symbols from the final symbol table.
                # The assembly keeps these routines in app_main's text atom.
                start = obj.functions[obj_name].offset
                main = obj.functions["lantern_app_main"].offset
                anchor = (start - main, ac.chunk(obj.text, start, 8))
            sites[caller] = offset, kind, anchor
    return sites


def check_startup_guard(isa, read, resume):
    code = read(resume, 12)
    if isa == "x86_64":
        valid = code.startswith(bytes.fromhex("4885c075")) or code.startswith(bytes.fromhex("4885c00f85"))
    elif isa == "arm64":
        valid = int.from_bytes(code[:4], "little") & 0xff00001f == 0xb5000000
    else:
        valid = (int.from_bytes(code[:2], "little") & 0xe383 == 0xe101 or
                 int.from_bytes(code[:4], "little") & 0x1fff07f == 0x00051063)
    ac.require(valid, f"missing startup status guard at {resume:#x}: {code.hex()}")


def check(directory, target, preset, binary, prefixes, nm, app=False):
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
        for caller, (offset, kind, anchor) in caller_sites(directory, preset, prefix, os_name, isa).items():
            if caller in APP_CALLERS and not app:
                continue
            entries = symbols.get(caller if caller in APP_CALLERS else prefix + caller, ())
            if anchor is not None:
                delta, prologue = anchor
                main, = symbols[prefix + "lantern_app_main"]
                entry = main + delta
                ac.require(read(entry, len(prologue)) == prologue,
                           f"{binary}: incorrect placed prologue for {prefix}{caller}")
                entries = (entry,)
            transfers = []
            for entry in entries:
                try:
                    site, resume, destination = call_target(read, isa, entry + offset, kind)
                except ac.ArtifactError:
                    continue
                if destination == address:
                    transfers.append(dict(site=hex(site), resume=hex(resume), destination=hex(destination)))
            ac.require(len(transfers) == 1, f"{binary}: {prefix}{caller} does not uniquely call {prefix}{FN}")
            transfer, = transfers
            if isa == "riscv64":
                site = int(transfer["site"], 16) + SAIL_RAM_START
                resume = int(transfer["resume"], 16) + SAIL_RAM_START
                ac.require(SAIL_RAM_START <= site < resume < SAIL_RAM_END and resume % 2 == 0,
                           f"{binary}: {caller} call or return outside the Sail placement")
            if caller == "lantern_app_start":
                check_startup_guard(isa, read, int(transfer["resume"], 16))
            callers[caller] = transfer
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
        yield check(directory, target, preset, app, ("",) if isa == "riscv64" else ("", "lx_"), nm, True)
        for fork in ac.FORKS:
            for profile in profiles:
                runner = directory / f"runner-{preset}-{fork}{profile}{ext}"
                yield check(directory, target, preset, runner, ("",), nm)
        if write_bodies:
            (directory / f"store-size-{preset}.bin").write_bytes(model_bytes(os_name, isa, preset))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target")
    parser.add_argument("--nm", default="llvm-nm")
    args = parser.parse_args()
    for record in check_target(Path("build") / args.target, args.target, args.nm, True):
        print(json.dumps(record, sort_keys=True))
