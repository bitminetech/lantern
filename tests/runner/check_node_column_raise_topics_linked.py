#!/usr/bin/env python3
"""Bind the subnet projection and both column digest subscriptions."""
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


ROOT = "lantern_node_column_raise_topics"
CALLERS = ("lantern_node_subscribe",)


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    return code


# From the store-slot return to the metadata update. Check the old mask
# snapshot, new custody call, modulo projection and both digest transfers.
HANDOFF = {
    "x86_64": (
        "4885c0740948c744244000000000488b442440488b7c2448488b7424504c8b4424584c8b4c2460488983c016"
        "0000f30f6f83b8010000f30f7f442430488bb3f8030000483bb3b8160000480f42b3b8160000488dbba80200"
        "00488d93d8020000488d8bb8010000",
        "488d7c24304c896424204c896c242848897c24084531e44531ed48c74424100000000048c744241800000000"
        "4c8b83100400004d85c00f84ff0000004531c94981f980000000734e4c89c831d249f7f0488b7424084c0fa3"
        "0e73144883fa407306490fabd4eb08488d4ac0490fabcd4c0fa38bb801000073184883fa407308480fab5424"
        "10eb0a488d4ac0480fab4c241849ffc1eba9488b44241048894424404c89642448488b44241848894424504c"
        "896c2458488d7c2440488d742460",
        "4885c075734c8b6424604c8b6c246848c7042400000000488b0424483d8000000073554883f8407306490fa3"
        "c4eb08488d48c0490fa3cd7339bf0b000000488b3424488b93f0000000b90d000000",
        "488b93100200004885d27413bf0b000000488b3424b90d000000",
        "48ff0424eb9f4c8b6424204c8b6c242848ff83b00000004c89642420488d7c24204c89ee",
    ),
    "arm64": (
        "400000b4ff4300f9e04340f9e14740f9eb4b40f9ec4f40f9ed5340f9ee5740f960620bf969aa5ba9e92b07a9"
        "69fe41f93f011aeb21219a9a60a20a9162620b9163e20691",
        "e0c30191f55b06a9150080d2160080d2190080d21a0080d2690a42f9690700b41b0080d27f0302f142030054"
        "6a0bc99a4aed099b2b0080d26b21ca9a6cff43d30d686c386e0b4092ad25ce9acd0000365f0101f162000054"
        "b5020baa02000014d6020baa6c020c8b8de14639ad25ce9acd0000365f0101f16200005439030baa02000014"
        "5a030baa7b070091e6ffff17f95708a9fa5b09a9e0030291e1830291",
        "200300b5f96b4aa91b0080d27f0302f1a20200547f0301f1620000542927db9a03000014690301d14927c99a"
        "89010036600180d2e1031baa627a40f9a30180d2",
        "620a41f9a20000b4600180d2e1031baaa30180d2",
        "7b070091ebffff17f55b46a9695a40f929050091695a00f9f53300f9e0830191e10316aa",
    ),
    "riscv64": (
        "11c102f00275a275427ee27e066f85689388086ca69823b0a80083b2841b03b3041c16e81aec83b5843f63f3"
        "8501e2851385842a1386842d9386841b",
        "08084ee052e48149014a014d014c83bc0441638d0c0c814b9302000863f35b0633f39b038543b393630013de"
        "3b00b30ec50183ce0e0013ff7b00b3deee0193fe1e00638b0e00930f00046375f301b3e9790019a0336a7a00"
        "b38ec40183ce8e1bb3deee0193fe1e00638b0e00930f00046375f301336d7d0019a0336c7c00850b61bf6af0"
        "4ef462f852fc08108c00",
        "39e9066d266c814b9302000863f55b049302000463f55b0033537d0129a013830bfc33536c00137313006304"
        "03022d45de85f078b546",
        "03b6042101ca2d45de85b546",
        "850b55bf8269226a83b2040b850223b8540a4ee00a85d285",
    ),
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
                size = slot.CALL_BYTES[isa]
                spans = list(map(bytes.fromhex, HANDOFF[isa]))
                positions = slot.decoded_calls(isa, text, start, leaf)
                ac.require(len(positions) == 1, f"{path}: wrong topic mask call count")
                cursor = positions[0] - len(spans[0]) - len(spans[1]) - 2 * size
                ac.require(cursor >= 0, f"{path}: missing caller setup")
                targets = ("lantern_node_store_slot", "lantern_node_custody_columns", name,
                           "lantern_node_sub", "lantern_node_sub", "lantern_node_enr_entries")
                for callee, span in zip(targets, [*spans, b""], strict=True):
                    site = start + cursor
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == address(callee), f"{path}: wrong transfer to {callee}")
                    cursor += size
                    sites.append(dict(caller=caller, callee=callee, entry=start, site=site, resume=start + cursor,
                                      displacement=disp, operand=operand.hex()))
                    ac.require(text[cursor:cursor+len(span)] == span, f"{path}: wrong continuation of {callee}")
                    cursor += len(span)
                ac.require(cursor <= len(text), f"{path}: topic loop outside caller")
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
