#!/usr/bin/env python3
"""Bind validated gossip, column lookup, envelope admission and byte ownership."""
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


ROOT = "lantern_node_envelope_gossip"
CALLERS = ("lantern_node_event",)


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


# Check the topic, block lookup, sampled columns and admission guard,
# then publication, conditional processing and message release.
HANDOFF = {
    "x86_64": (
        "49837d100f0f850d010000498d7c2458",
        "4883f8ff0f841202000048894424504889542458488b427048894424304885c07439498d7c2458"
        "4889fe488bbb000100004801df488d9300010000488d4c2420",
        "4c8b4c2420488b7424284c89c84809f00f94c00fb6c04889442438488b542458488b42584889442420"
        "488b82e00000004889442428488d7c2420488d742440",
        "4885c00f858a01000048837c2440000f847e010000488b542458498b442430488982d8000000498b4558488982e8000000"
        "488b4310488982f0000000488b442440488982e0000000488b442448488942604885c0740a488b7c2450",
        "4c89ef"),
    "arm64": (
        "3f3d00f1a1060054a0620191",
        "1f0400b1600d0054e00709a9203840f9e03b00f9800100b4a0620191e10300aa608240f96002008b62020491e3830191",
        "eb4746a9600111aa1f0000f1e0179f9ae03f00f9eb4f40f9692d40f96a7140f9e92b06a9e0830191e1030291",
        "600a00b5e94340f9290a00b4eb4f40f9a91a40f9696d00f9c92e40f9697500f9690a40f9697900f9"
        "e92b48a9697100f96a3100f96a0000b4e04b40f9",
        "e00316aa"),
    "riscv64": (
        "3d436392620c13858905",
        "fd526309551a2af82efca8792ae805c513858905aa8503b504102695138604108a86",
        "826e226f33e5ee01133515002aec62738332830516e08332030e16e40a850c10",
        "631105168272638e0214627383b20903233c530c83328a052334530e83b204012338530e82722330530ea27223305306638702004275",
        "5285"),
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
                header, query, prepare, guard, save = map(bytes.fromhex, HANDOFF[isa])
                columns = site - len(prepare) - size
                find = columns - len(query) - size
                go = site + size + len(guard)
                drop = go + size + len(save)
                ac.require(start <= find - len(header) and drop + size <= start + len(text),
                           f"{path}: envelope handling outside caller")
                for pc, expected in ((find - len(header), header), (find + size, query), (columns + size, prepare),
                                     (site + size, guard), (go + size, save)):
                    ac.require(read(pc, len(expected)) == expected, f"{path}: wrong envelope handling at {pc:#x}")
                for pc, callee in ((find, "lantern_node_find_block"), (columns, "lantern_node_columns_held"),
                                   (go, "lantern_node_envelope_go"), (drop, "lantern_node_drop_message"), (site, name)):
                    dest, disp, operand = signed_call(isa, read, pc, int(isa == "x86_64"))
                    ac.require(dest == address(callee), f"{path}: wrong transfer to {callee}")
                sites.append(dict(caller=caller, entry=start, site=site, resume=site + size,
                                  lookup=find, columns=columns, schedule=go, release=drop,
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
