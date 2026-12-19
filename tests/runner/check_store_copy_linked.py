#!/usr/bin/env python3
"""Bind Store resize bytes, entry placement, and caller transfers in linked products."""

import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_sha256_at_linked import patch_local
from check_db_size_linked import call_target
from check_seen_size_linked import archive_object, SAIL_RAM_START, SAIL_RAM_END
from check_sha256_short_linked import executable_text, symbol_addresses

FN = "lantern_store_copy"
APP_CALLERS = ("lantern_app_grow",)


def linked_body(image, relocations, isa):
    if isa != "riscv64":
        ac.require(not relocations, "unexpected Store copy relocations")
        return image
    edges = [(off, 408) for off in (12, 20, 32, 48, 56, 68)]
    edges += [(92, 144), (144, 172), (208, 260), (260, 288), (312, 364), (364, 400)]
    ac.require(relocations == [(site, f".local+{target:#x}", "R_RISCV_BRANCH") for site, target in edges],
               "unexpected RV64 resize branches")
    result = bytearray(image)
    for site, target in edges:
        patch_local(result, site, "R_RISCV_BRANCH", target)
    ac.check_riscv_instruction_boundaries(result)
    return bytes(result)


@cache
def model_bytes(os_name, isa, preset):
    _, source, images, relocs, variants = ac.parse_lean_image(ac.lean_image_path(ac.ROOT, isa, FN), isa)
    ac.require(source == "common", "unexpected Store resize object kind")
    indices = [i for os, p, fork, i in variants if os in (None, os_name) and p == preset and fork is None]
    ac.require(len(indices) == 1, f"{os_name}-{isa}/{preset}: missing or ambiguous proof image")
    index, = indices
    return linked_body(images[index], relocs[index], isa)


@cache
def caller_sites(directory, preset, prefix, os_name, isa):
    sites = {}
    members = [("app", APP_CALLERS)]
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
            ac.require(len(relocs) == 1, f"{directory}/{preset}/{prefix}{caller}: expected one resize call")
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


def check_resize_call(isa, read, site, resume):
    # Check the three pointer arguments, the Store arm of the dispatch and
    # its jump to the shared status check. The other calls carry relocations.
    if isa == "x86_64":
        valid = (read(site - 28, 15) == bytes.fromhex("498b3c244c89ee4c89fa4885ed7507")
                 and read(site - 8, 8) == bytes.fromhex("eb124883fd017507")
                 and read(resume, 2) == bytes.fromhex("eb05")
                 and read(resume + 7, 4) == bytes.fromhex("4885c075"))
    elif isa == "arm64":
        valid = (read(site - 32, 16) == bytes.fromhex("a00240f9e10316aae20318aa740000b5")
                 and read(site - 12, 12) == bytes.fromhex("060000149f0600f161000054")
                 and read(resume, 4) == bytes.fromhex("02000014")
                 and int.from_bytes(read(resume + 8, 4), "little") & 0xff00001f == 0xb5000000)
    else:
        valid = (read(site - 28, 12) == bytes.fromhex("03b50900d2855a8663170900")
                 and read(site - 8, 8) == bytes.fromhex("29a8854263175900")
                 and read(resume, 2) == bytes.fromhex("29a0")
                 and int.from_bytes(read(resume + 10, 2), "little") & 0xe383 == 0xe101)
    ac.require(valid, f"missing Store copy argument setup or return guard at {site:#x}")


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
            site, resume = int(transfer["site"], 16), int(transfer["resume"], 16)
            check_resize_call(isa, read, site, resume)
            transfer["operand"] = read(site, resume - site).hex()
            transfer["caller_sha256"] = hashlib.sha256(read(site - 32, 32 + resume - site + 16)).hexdigest()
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
            (directory / f"store-copy-{preset}.bin").write_bytes(model_bytes(os_name, isa, preset))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target")
    parser.add_argument("--nm", default="llvm-nm")
    args = parser.parse_args()
    for record in check_target(Path("build") / args.target, args.target, args.nm, True):
        print(json.dumps(record, sort_keys=True))
