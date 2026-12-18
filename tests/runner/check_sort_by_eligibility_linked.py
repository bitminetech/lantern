#!/usr/bin/env python3
"""Bind the validator eligibility sort and the Electra upgrade call."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_sha256_at_linked import patch_local
import check_node_store_slot_linked as slot
from check_get_seed_linked import function_image, profiles, signed_call
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses

LEAF = "lantern_sort_by_eligibility"
CALLERS = ("lantern_electra_upgrade_to_electra",)

# Check the count store, entries and count pointers, resolution of the
# validator list in the Deneb state and immediate continuation.
SETUP = {
    "x86_64": ("48897810488d7010488d78184d8b8630010800498b9628010800",
               "48897810488d7010488d78184d8b8630110000498b9628110000", "4c01f2", "488dbc2498000000"),
    "arm64": ("8d0b00f98063009181430091102580d21001a0f2e26a70f8102680d21001a0f2e96a70f8",
              "8d0b00f98063009181430091e29648f9e99a48f9","e202028b","e0630391010c80d2"),
    "riscv64": ("2338cd0113058d0193050d01b708080093880813d69883b20800b708080093888812",
                "2338cd0113058d0193050d01856893880813d69883b20800856893888812","d69803b608005696","a81893050006"),
}
BRANCHES = [(8,24), (20,64), (28,228), (72,224), (92,148), (124,136),
            (136,148), (184,196), (196,224), (220,64), (224,8)]


def op(site):
    return "R_RISCV_JAL" if site in (20,220,224) else "R_RISCV_BRANCH"


def linked_body(target, preset, name):
    code, relocs = function_image(target, preset, "electra", name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    ac.require(relocs == [(off, f".local+{to:#x}", op(off)) for off, to in BRANCHES],
               f"{name}: unexpected local branches")
    code = bytearray(code)
    for off, to in BRANCHES:
        if op(off) == "R_RISCV_BRANCH":
            patch_local(code, off, op(off), to)
            continue
        ac.require(code[off:off+4] == bytes.fromhex("6f000000"), "expected JAL x0")
        delta = (to-off) & 0x1fffff
        word = (0x6f | (delta >> 20) << 31 | ((delta >> 1) & 1023) << 21
                | ((delta >> 11) & 1) << 20 | (delta & 0xff000))
        code[off:off+4] = word.to_bytes(4, "little")
    ac.check_riscv_instruction_boundaries(code)
    return bytes(code)


def transfer(isa, preset, name, start, text, leaf, read):
    mainnet, minimal, tail, restore = SETUP[isa]
    before = bytes.fromhex((mainnet if preset == "mainnet" else minimal) + tail)
    positions = slot.decoded_calls(isa, text, start, leaf)
    ac.require(len(positions) == 1, f"{name}: expected one direct call")
    off, = positions
    ac.require(off >= len(before) and text[off - len(before):off] == before,
               f"{name}: incorrect input address sequence")
    site = start + off
    resume = site + slot.CALL_BYTES[isa]
    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
    ac.require(dest == leaf and resume + 4 <= start + len(text), f"{name}: incorrect transfer")
    if isa == "riscv64":
        ac.require((site + disp) % 2 == 0, "odd JALR address")
    if restore:
        after = bytes.fromhex(restore)
        ac.require(read(resume, len(after)) == after, f"{name}: incorrect caller continuation")
    return dict(caller=name, entry=start, site=site, resume=resume,
                displacement=disp, operand=operand.hex())


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    os_name, isa = target.split("-")
    reports = []
    for path, preset, accelerated in profiles(directory, target):
        app = path.name.startswith("lantern-")
        if not app and (not all_binaries or "-electra" not in path.name):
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
            obj = archive_object(directory, preset, "", "electra", os_name, isa)
            start = named(prefix + CALLERS[0])
            leaf = (named(LEAF) if isa == "riscv64" else
                    start + obj.functions[LEAF].offset - obj.functions[CALLERS[0]].offset)
            sites = []
            for caller in CALLERS:
                at = named(prefix + caller)
                text = read(at, obj.functions[caller].size)
                sites.append(transfer(isa, preset, caller, at, text, leaf, read))
            name = LEAF
            profile = "lx" if prefix or accelerated else "scalar"
            body = linked_body(target, preset, name)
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
                stem = "sort-by-eligibility"
                (directory / f"{stem}-{preset}-{profile}.bin").write_bytes(body)
            entries.append(dict(name=name, profile=profile, address=leaf, bias=bias, calls=sites,
                                body_sha256=hashlib.sha256(body).hexdigest()))
        if LEAF in syms:
            ac.require({x["address"] for x in entries} == syms[LEAF], f"{path}: unbound {LEAF}")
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
