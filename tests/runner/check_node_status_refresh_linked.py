#!/usr/bin/env python3
"""Bind the status scan, stream room, cutoff arithmetic and versioned request."""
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


ROOT = "lantern_node_status_refresh"
CALLERS = ("lantern_node_sync",)


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    branches = [(8, 24, 0x0062e063), (52, 64, 0x00031063), (76, 4, 0x00029063)]
    ac.require(relocs == [(i, f".local+0x{to:x}", "R_RISCV_BRANCH")
                          for i, to, op in branches],
               f"{name}: unexpected local branches")
    data = bytearray(code)
    for i, to, op in branches:
        ac.require(struct.unpack_from("<I", code, i)[0] == op, f"{name}: wrong branch at {i}")
        delta = to - i
        bits = (((delta >> 12) & 1) << 31 | ((delta >> 5) & 63) << 25 |
                ((delta >> 1) & 15) << 8 | ((delta >> 11) & 1) << 7)
        struct.pack_into("<I", data, i, op | bits)
    ac.check_riscv_instruction_boundaries(data)
    return bytes(data)


# Inline stream-room and time guards, peer view and status publication.
# Only the refresh interval changes between presets. Resolve each call separately.
HANDOFF = {
    "x86_64": (
        "488b83e0000000482b838800000031d248f7b3a8000000488b8b900000004839c10f8381010000488b8350"
        "030000"
        "{slots}"
        "48f7e10f826c010000488b4b104829c10f825f01000048894c24204c8bab800000004c8b63784901dc4d85"
        "ed0f84430100004c896c242848c7442430f0000000498d7c2410488d742420488d542438",
        "4885c00f8518010000488b4424384883f8ff0f84090100004869c0f00000004901c4488d7c2420",
        "4889ef4889bc24980000004889b424a00000004c898424a80000004c898c24b0000000488d7f08488db424"
        "90000000",
        "4885c0740c48c784249000000000000000488b842490000000488bbc2498000000488bb424a00000004c8b"
        "8424a80000004c8b8c24b00000004889c7488db3d80200004889bc24c0000000488dbc24c0000000488d94"
        "24c8000000",
        "4885c0740c48c78424c800000000000000488b8424c8000000488bbc24c0000000be0100000041b8540000"
        "004883f806720bbe0200000041b85c000000bf01000000498b1424488d4c2420",
        "4885c0740c488b431049898424e8000000",
    ),
    "arm64": (
        "6c7240f96d4640f98c010dcb6d5640f98c09cd9a6b4a40f97f010ceba208005469aa41f9"
        "{slots}"
        "2b7dca9b2b0800b5297d0a9b6a0a40f94a0109eba3070054ea3300f9753e40f9764240f97502158b160700"
        "b4091e80d2f6a706a9a0420091e1830191e2e30191",
        "200600b5e93f40f93f0500b1c00500540a1e80d235550a9be0830191",
        "e00314aae16f00f9eb7300f9ec7700f9ed7b00f9ee7f00f900200091e1430391",
        "400000b4ff6b00f9e06b40f9e16f40f9eb7340f9ec7740f9ed7b40f9ee7f40f961620b91e08300f9e28b00"
        "f9e0030491e2230491",
        "400000b4ff8700f9e08740f9e28b40f9e90300aa210080d2840a80d23f1900f163000054410080d2840b80"
        "d2200080d2a20240f9e3830191",
        "600000b4690a40f9a97600f9",
    ),
    "riscv64": (
        "83b2040903b3040e83b384083303734083b3840a3353730263fa620c83b20435"
        "{slots}"
        "b3b362026393030cb382620203b30401636d530a330353401ae003ba040883b98407a69963030a0a52e493"
        "02000f16e8138509018a853008",
        "49e5e2627d53638262081303000fb382620296990a85",
        "4a85aefc72e176e57ae921058c18",
        "11c182f84675e6750a6eaa6e4a6f9385842d2af132f908113011",
        "11c102f52a754a7685451307400519436365650089451307c005054503b609008a86",
        "09c583b2040123b4590e",
    ),
}
INTERVAL = {"x86_64": ("b910000000", "b904000000"), "arm64": ("0a0280d2", "8a0080d2"),
            "riscv64": ("4143", "1143")}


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
                size = slot.CALL_BYTES[isa]
                interval = INTERVAL[isa][int(preset == "minimal")]
                spans = [bytes.fromhex(v.format(slots=interval)) for v in HANDOFF[isa]]
                targets = (name, "lantern_node_status_bytes", "lantern_node_store_slot", "lantern_node_fork",
                           "lantern_node_open", "lantern_node_sidecar_retry")
                cursor = text.find(spans[0])
                ac.require(cursor >= 0 and text.count(spans[0]) == 1, f"{path}: missing refresh setup")
                ac.require(slot.decoded_calls(isa, text, start, leaf) == [cursor + len(spans[0])],
                           f"{path}: wrong refresh sites")
                for span, callee in zip(spans, targets, strict=True):
                    ac.require(text[cursor:cursor+len(span)] == span, f"{path}: wrong setup for {callee}")
                    cursor += len(span)
                    site = start + cursor
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == address(callee), f"{path}: wrong transfer to {callee}")
                    cursor += size
                    sites.append(dict(caller=caller, callee=callee, entry=start, site=site, resume=start + cursor,
                                      displacement=disp, operand=operand.hex()))
                ac.require(cursor <= len(text), f"{path}: refresh outside caller")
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
