#!/usr/bin/env python3
"""Bind both gossip cache entries, ordered frees and clearing after publication."""
import argparse
from functools import cache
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


ROOT = "lantern_node_gossip_shed"
CALLERS = ("lantern_node_step",)


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


# Fixed spans between the slot, selection, two capacity and two FREE
# calls. Both full 56-byte clears follow their corresponding ID transfer.
HANDOFF = {
    "x86_64": (
        "4885c0740c48c784241001000000000000488b842410010000488bbc2418010000488bb424200100004c8b842428010000"
        "4c8b8c243001000048898424a0000000488b83a817000048898424a8000000488b83b017000048898424b0000000"
        "488b838017000048898424b8000000488b83e017000048898424c0000000488b83e817000048898424c8000000"
        "488b83b817000048898424d0000000488dbc24a0000000488db424d8000000",
        "4885c00f85a80000004883bc24d800000000744bbf20000000",
        "4885c00f848a000000bf03000000488bb424d800000031d2",
        "488d938017000031c04889024889420848894210488942184889422048894228488942304883bc24e0000000007447bf20000000",
        "4885c07438bf03000000488bb424e000000031d2",
        "488d93b817000031c0488902488942084889421048894218488942204889422848894230"),
    "arm64": (
        "400000b4ff9b00f9e09b40f9e19f40f9eba340f9eca740f9edab40f9eeaf40f9e07300f910f082d26a02108b491540f9"
        "e97700f9491940f9e97b00f9490140f9e97f00f9493140f9e98300f9493540f9e98700f9491d40f9e98b00f9e0830391e1630491",
        "e00300b5e98f40f9c90100b4000480d2",
        "400300b4600080d2e18f40f9020080d2",
        "10f082d26a02108b5f7d00a95f7d01a95f7d02a95f1900f9e99340f9c90100b4000480d2",
        "600100b4600080d2e19340f9020080d2",
        "10f782d26a02108b5f7d00a95f7d01a95f7d02a95f1900f9"),
    "riscv64": (
        "11c182f10e75ae754e7eee7e126f2ae1856893880878338314018332830216e58332030316e98332030016ed8332030616f1"
        "8332830616f58332830316f908012c19",
        "49e9ea726383020413050002",
        "3dcd0d45ea750146",
        "85689388087833831401233003002334030023380300233c03002330030223340302233803028e626383020413050002",
        "1dc90d458e650146",
        "85689388887b33831401233003002334030023380300233c0300233003022334030223380302"),
}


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
            profile = "lx" if prefix or accelerated else "scalar"
            member = "common"
            obj = get_object(directory, preset, "", member, os_name, isa)
            name = ROOT
            anchor = slot.ANCHOR

            def address(symbol):
                if isa == "riscv64":
                    return named(symbol)
                return named(prefix + anchor) + obj.functions[symbol].offset - obj.functions[anchor].offset

            leaf = address(name)
            sites = []
            for caller in CALLERS:
                start = address(caller)
                text = read(start, obj.functions[caller].size)
                positions = slot.decoded_calls(isa, text, start, leaf)
                ac.require(len(positions) == 1, f"{path}: wrong {caller} sites {positions}")
                site = start + next(iter(positions))
                size = slot.CALL_BYTES[isa]
                prepare, guard, submit, advance, second, clear = map(bytes.fromhex, HANDOFF[isa])
                current = site - len(prepare) - size
                room0 = site + size + len(guard)
                free0 = room0 + size + len(submit)
                room1 = free0 + size + len(advance)
                free1 = room1 + size + len(second)
                ac.require(start <= current and free1 + size + len(clear) <= start + len(text),
                           f"{path}: retirement outside caller")
                for location, expected in ((current, prepare), (site, guard), (room0, submit),
                                           (free0, advance), (room1, second), (free1, clear)):
                    ac.require(read(location + size, len(expected)) == expected,
                               f"{path}: wrong retirement sequence following {location:#x}")
                for pc, callee in ((current, "lantern_node_store_slot"), (room0, "lantern_node_room"),
                                   (free0, "lantern_node_ids"), (room1, "lantern_node_room"),
                                   (free1, "lantern_node_ids"), (site, name)):
                    dest, disp, operand = signed_call(isa, read, pc, int(isa == "x86_64"))
                    ac.require(dest == address(callee), f"{path}: wrong transfer to {callee}")
                sites.append(dict(caller=caller, entry=start, site=site, resume=site + size,
                                  slot_site=current, capacity=[room0, room1], release=[free0, free1],
                                  displacement=disp, operand=operand.hex()))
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
            entries.append(dict(name=name, profile=profile, address=leaf, bias=bias, calls=sites, member=member,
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
