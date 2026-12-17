#!/usr/bin/env python3
"""Bind all six PTC queries against the linked vote function."""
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


EXTEND = "lantern_head"
DECISION_CALLERS = ("lantern_gloas_node_build_on_full", "lantern_validate_execution_payload_bid_gossip")
CALLERS = {"lantern_payload_vote": (EXTEND, *DECISION_CALLERS)}


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "gloas", name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


def wrapper(isa, preset, caller, which):
    # The first call takes timeliness, the second availability. Both are
    # affirmative for extension and negative for building on a full block.
    yes = caller == EXTEND
    main = preset == "mainnet"
    length = 64 if main else 2
    offset = 288 + which * 2 * length
    hx = bytes.fromhex

    def word(v):
        return struct.pack("<I", v)

    if isa == "x86_64":
        base = 32
        start = hx("488bbc2410010000")
        args = hx("488d7c24") + bytes([base]) + hx("488db424") + word(base+184)
        reload = hx("488b8424") + word(base+184)
        masks = [hx("48b8") + struct.pack("<Q", (2**64-1)//z) for z in (3, 5, 17, 257)]
        zero = hx("48c7c000000000")
        inverse = zero if yes else hx("48c7c0ffffffff")
        threshold = hx("48c7c0") + word(4*length)
    elif isa == "arm64":
        base = 96
        start = hx("e0ab40f9")
        args = word(0x910003e0 | base << 10) + word(0x910003e1 | (base+184) << 10)
        reload = word(0xf94003e0 | (base+184) << 7)
        masks = [hx(s) for s in ("e9f300b2", "e9e700b2", "e9cf00b2", "e99f00b2")]
        zero = hx("090080d2")
        inverse = zero if yes else hx("09008092")
        threshold = word(0xd2800009 | length << 7)
    else:
        base = 0
        start = hx("4e75")
        args = hx("0a852c19")
        reload = hx("6a75")
        masks = [hx(s) for s in (
            "b752550593825255b20293825255b20293825255b20293825255",
            "b732330393823233b20293823233b20293823233b20293823233",
            "b7f2f0009382120fb2029382f2f0b2029382120fb2029382f2f0",
            "b702ff009382f20fc2029382f20fc2029382f20f")]
        zero = hx("8142")
        inverse = zero if yes else hx("fd52")
        threshold = hx("93020010" if main else "a142")

    def store(i):
        pos = base+i*8
        if isa == "arm64":
            return word(0xf90003e9 | pos << 7)
        if isa == "riscv64":
            return struct.pack("<H", 0xe016 | (pos & 56) << 7 | (pos & 448) << 1)
        return hx("48894424") + bytes([pos]) if pos < 128 else hx("48898424") + word(pos)

    def load(pos, short=False):
        if isa == "arm64":
            return word((0x79400009 | pos << 9) if short else (0xf9400009 | pos << 7))
        if isa == "riscv64":
            return word((0x55283 if short else 0x53283) | pos << 20)
        return hx("480fb787" if short else "488b87") + word(pos)

    code = start
    for i, v in enumerate(masks + [inverse, load(272), threshold]):
        code += v + store(i)
    for i in range(16):
        if main or i < 2:
            code += load(offset + 8*(i//2) + length*(i%2), not main)
        elif i == 2:
            code += zero
        code += store(i+7)
    return code + args, reload


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    return check_gloas(directory, target, nm, bodies, all_binaries, CALLERS, image, wrapper, 2, "payload-vote")


def check_gloas(directory, target, nm, bodies, all_binaries, callers, body_image, setup, count, stem):
    os_name, isa = target.split("-")
    reports = []
    get_object = cache(archive_object)
    for path, preset, accelerated in profiles(directory, target):
        app = path.name.startswith("lantern-")
        if not app and (not all_binaries or "-gloas" not in path.name):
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
            member = "gloas"
            obj = get_object(directory, preset, "", member, os_name, isa)
            anchor = "lantern_gloas_node_import"

            def address(symbol):
                if isa == "riscv64":
                    if symbol == "lantern_head":
                        # One head per fork. Match the Gloas copy by object order.
                        anchors = sorted(named(f"lantern_{f}_node_import") for f in ac.FORKS)
                        heads = sorted(syms[symbol])
                        ac.require(len(heads) == len(anchors), f"{path}: head multiplicity")
                        return heads[anchors.index(named(anchor))]
                    return named(symbol)
                return named(prefix + anchor) + obj.functions[symbol].offset - obj.functions[anchor].offset

            for name in callers:
                leaf = address(name)
                sites = []
                for caller in callers[name]:
                    start = address(caller)
                    text = read(start, obj.functions[caller].size)
                    positions = slot.decoded_calls(isa, text, start, leaf)
                    ac.require(len(positions) == count, f"{path}: wrong {caller} sites {positions}")
                    for which, off in enumerate(sorted(positions)):
                        before, after = setup(isa, preset, caller, which)
                        site = start + off
                        resume = site + slot.CALL_BYTES[isa]
                        dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                        ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                                   f"{path}: wrong transfer to {name}")
                        ac.require(off >= len(before) and text[off-len(before):off] == before and
                                   read(resume, len(after)) == after, f"{path}: wrong {caller} setup or reload")
                        sites.append(dict(caller=caller, entry=start, site=site, resume=resume,
                                          displacement=disp, operand=operand.hex()))
                body = body_image(target, preset, name)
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
                    (directory / f"{stem}-{preset}-{profile}.bin").write_bytes(body)
                entries.append(dict(name=name, profile=profile, address=leaf, bias=bias, calls=sites, member=member,
                                    body_sha256=hashlib.sha256(body).hexdigest()))
        for name in callers:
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
