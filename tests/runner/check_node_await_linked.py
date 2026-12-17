#!/usr/bin/env python3
"""Bind the block availability transition and all three import decisions."""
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


ROOT = "lantern_node_await"
CALLERS = ("lantern_node_event", "lantern_node_blob_added")


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


# Saved index and block address, fork arguments, fork result and sidecar guard,
# availability inputs and output pointers, then the guarded import arguments.
# Keep the branch displacements so the decoded skips cover the intended calls.
HANDOFF = {
    ("x86_64", "lantern_node_event"): (
        "488b7c2448 48897c2470 4869d7f8000000 48035340 4801da 4889542478 488b7a40 "
        "488db3d8020000 4889bc2480000000 488dbc2480000000 488d942488000000",
        "4885c0 740c 48c784248800000000000000 488b842488000000 488bbc2480000000 "
        "4889842480000000 48c784248800000000000000 4883f807 7312 488b7c2478",
        "4889842488000000 488dbc2480000000 488b742478 4883c658",
        "4885c0 7516 488b542478 48837a6000 740a 488b7c2470"),
    ("x86_64", "lantern_node_blob_added"): (
        "4889c7 48893c24 4869d7f8000000 48035340 4801da 4889542408 488b7a40 "
        "488db3d8020000 48897c2410 488d7c2410 488d542418",
        "4885c0 7409 48c744241800000000 488b442418 488b7c2410 4889442410 "
        "48c744241800000000 4883f807 730f 488b7c2408",
        "4889442418 488d7c2410 488b742408 4883c658", "4885c0 7515 488b542408 48837a6000 7409 488b3c24"),
    ("arm64", "lantern_node_event"): (
        "e04740f9 e06f00f9 622240f9 6202028b 091f80d2 0208099b 402040f9 61620b91 e06300f9 e26b00f9 e0030391 e2230391",
        "400000b4 ff6700f9 e06740f9 e26b40f9 e06300f9 ff6700f9 1f1c00f1 82000054 e00302aa",
        "e06700f9 e0030391 e16b40f9 21600191", "c00000b5 e96b40f9 293140f9 690000b4 e06f40f9"),
    ("arm64", "lantern_node_blob_added"): (
        "e01700f9 622240f9 6202028b 091f80d2 0208099b 402040f9 61620b91 e00b00f9 e21300f9 e0430091 e2630091",
        "400000b4 ff0f00f9 e00f40f9 e21340f9 e00b00f9 ff0f00f9 1f1c00f1 82000054 e00302aa",
        "e00f00f9 e0430091 e11340f9 21600191", "c00000b5 e91340f9 293140f9 690000b4 e01740f9"),
    ("riscv64", "lantern_node_event"): (
        "2275 aafc b060 2696 9302800f b3025502 1696 2862 9385842d aaf0 b2f8 8810 b010",
        "11c1 82f4 2675 4676 aaf0 82f4 9d42 63785500 3285",
        "aaf4 8810 c675 93858505", "19e9 c672 83b20206 63870200 6675"),
    ("riscv64", "lantern_node_blob_added"): (
        "2aec b060 2696 9302800f b3025502 1696 2862 9385842d 2ae0 32e8 0a85 3000",
        "11c1 02e4 2265 4266 2ae0 02e4 9d42 63785500 3285",
        "2ae4 0a85 c265 93858505", "19e9 c262 83b20206 63870200 6265"),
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
                expected = 2 if caller == "lantern_node_event" else 1
                ac.require(len(positions) == expected, f"{path}: wrong {caller} sites {positions}")
                size = slot.CALL_BYTES[isa]
                prior, check, before, after = map(bytes.fromhex, HANDOFF[isa, caller])
                for offset in positions:
                    site = start + offset
                    side = site - len(before) - size
                    fork = side - len(check) - size
                    submit = site + size + len(after)
                    ac.require(fork - len(prior) >= start and submit + size <= start + len(text),
                               f"{path}: truncated handoff in {caller}")
                    for pc, seq in ((fork, prior), (side, check), (site, before), (submit, after)):
                        ac.require(read(pc - len(seq), len(seq)) == seq,
                                   f"{path}: wrong {caller} handoff at {pc:#x}")
                    for pc, callee in ((fork, "fork"), (side, "lacks_sidecars"), (submit, "try_import")):
                        dest, _, _ = signed_call(isa, read, pc, int(isa == "x86_64"))
                        ac.require(dest == address("lantern_node_" + callee), f"{path}: wrong {callee}")
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == leaf, f"{path}: wrong transfer to {name}")
                    sites.append(dict(caller=caller, entry=start, site=site, resume=site + size,
                                      fork_site=fork, sidecars_site=side, import_site=submit,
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
