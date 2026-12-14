#!/usr/bin/env python3
"""Bind the operation fork and secret hex decoder to linked callers and both core profiles."""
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

FORK = "lantern_node_op_fork"
HEX = "lantern_app_hex_digit"

# The two operation records come from the validation fork and NodeMessage.topic.
# The event and pool paths reload the result into different argument registers.
OPERATION = {
    "x86_64": ("4889442450 498b4d10 48894c2458 488d7c2450 488d742460", "488b542460", "488b4c2460"),
    "arm64": ("c10a40f9 e00709a9 e0430291 e1830291", "e25340f9", "e35340f9"),
    "riscv64": ("83350a01 2af8 2efc 0818 8c00", "0666", "8666"),
}

# Load the high and low ASCII bytes separately. After the second call both
# results must be reloaded and all three stack words cleared before use.
DIGITS = {
    "x86_64": (
        "410fb606 4889442420 488d7c2420 488d742428",
        "410fb64601 4889442420 488d7c2420 488d742430",
        "488b742428 488b442430 48c744242000000000 48c744242800000000 48c744243000000000",
    ),
    "arm64": (
        "e9024039 e93300f9 e0830191 e1a30191",
        "e9064039 e93300f9 e0830191 e1c30191",
        "ea3740f9 e03b40f9 ff7f06a9 ff3b00f9",
    ),
    "riscv64": (
        "83c20a00 16e0 0a85 2c00",
        "83c21a00 16e0 0a85 0c08",
        "a269 4265 02e0 02e4 02e8",
    ),
}


def transfers(isa, name, start, text, leaf, read):
    if name == FORK:
        caller = "lantern_node_event"
        setup, first, second = map(bytes.fromhex, OPERATION[isa])
        positions = slot.locate(text, setup, 1)
        restores = first, second
    else:
        caller = "lantern_app_engine_conf"
        high, low, restore = map(bytes.fromhex, DIGITS[isa])
        positions = slot.locate(text, high, 1) + slot.locate(text, low, 1)
        restores = low, restore
        ac.require(len(positions) == 2 and positions[1] == positions[0] + slot.CALL_BYTES[isa] + len(low),
                   f"{caller}: nonconsecutive hex calls")
    actual = slot.decoded_calls(isa, text, start, leaf)
    ac.require(len(positions) == 2 and positions == actual,
               f"{caller}: setups {positions}, transfers {actual}")
    sites = []
    for off, suffix in zip(positions, restores):
        site = start + off
        resume = site + slot.CALL_BYTES[isa]
        dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
        ac.require(dest == leaf and read(resume, len(suffix)) == suffix and resume + len(suffix) <= start + len(text),
                   f"{caller}: incorrect transfer or reload at {site:#x}")
        ac.require(isa != "riscv64" or (site + disp) % 2 == 0, "odd JALR address")
        sites.append(dict(caller=caller, entry=start, site=site, resume=resume,
                          displacement=disp, operand=operand.hex()))
    return sites


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    os_name, isa = target.split("-")
    reports = []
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
            for name in ((FORK, HEX) if app else (FORK,)):
                source, anchor, caller = (("common", slot.ANCHOR, "lantern_node_event") if name == FORK else
                                          ("app", "lantern_app_main", "lantern_app_engine_conf"))
                obj = archive_object(directory, preset, prefix, source, os_name, isa)
                anchor = prefix + anchor
                base = named(anchor) - obj.text_labels[anchor]

                def entry(symbol):
                    if isa == "riscv64":
                        return named(symbol)
                    return base + obj.functions[symbol].offset

                leaf = entry(name)
                start = entry(caller)
                text = read(start, obj.functions[caller].size)
                sites = transfers(isa, name, start, text, leaf, read)
                profile = "lx" if prefix or accelerated else "scalar"
                body, relocations = function_image(target, preset, None, name)
                ac.require(not relocations, f"{name}: unexpected relocation")
                if isa == "riscv64":
                    ac.check_riscv_instruction_boundaries(body)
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
                entries.append(dict(name=name, profile=profile, address=leaf, bias=bias, calls=sites,
                                    body_sha256=hashlib.sha256(body).hexdigest()))
        for name in ((FORK, HEX) if app else (FORK,)):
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
