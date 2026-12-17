#!/usr/bin/env python3
"""Bind envelope header, lookup, admission, retention and scheduling."""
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


ROOT = "lantern_node_envelope_event"
CALLERS = ("lantern_node_event",)


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


# The five transfers are checked separately from the fixed instruction spans.
# These span the event discriminator through the final envelope_go call.
HANDOFF = {
    "x86_64": (
        "4883f8110f8520010000 498b44241048894424384d8d64241849817c2410b4000000"
        "0f82f0000000498b4424084c01e08338640f85df000000488d7874",
        "4883f8ff0f84cc00000048894424504989d5498b7d40488db3d80200004889bc2480000000488dbc2480000000488d942488000000",
        "4885c0740c48c784248800000000000000488b842488000000488bbc2480000000"
        "4889442430498b45584889442420498b85e00000004889442428488d7c2420488d742440",
        "4885c0754d48837c24400074454c89e7",
        "498985d8000000498b442410498985e8000000488b4310498985f0000000488b44244849894560488b442440498985e0000000488b7c2450"),
    "arm64": (
        "3f4500f141070054a90a40f9e93f00f9b5620091a90a40f93fd102f1a3050054aa0640f9aa020a8b4b0140b97f9101f10105005440d10191",
        "1f0400b180040054e04b00f9f60301aac02240f961620b91e06300f9e26b00f9e0030391e2230391",
        "400000b4ff6700f9e06740f9e26b40f9e03b00f9c92e40f9ca7240f9e92b06a9e0830191e1030291",
        "e00100b5e94340f9a90100b4e00315aa",
        "c06e00f9a90a40f9c97600f9690a40f9c97a00f9e92b48a9ca3200f9c97200f9e04b40f9"),
    "riscv64": (
        "639b621083b2090116ece10983b209011303400b63e4620e03b389004e938363030093024006639b530c1303430793028103"
        "032803008328430023a0020123a21201032883008328c30023a4020123a61201032803018328430123a8020123aa1201"
        "032883018328c30123ac020123ae12012818",
        "fd52630f55062af82e8a03350a049385842daaf0b2f88810b010",
        "11c182f4267546762ae883328a0516e083320a0e16e40a850c10",
        "15ed8272638c02024e85",
        "233caa0c83b2090123345a0e83b2040123385a0ea27223305a06827223305a0e4275"),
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
                fork = site - len(prepare) - size
                find = fork - len(query) - size
                put = site + size + len(guard)
                go = put + size + len(save)
                ac.require(start <= find - len(header) and go + size <= start + len(text),
                           f"{path}: envelope handling outside caller")
                for pc, expected in ((find - len(header), header), (find + size, query), (fork + size, prepare),
                                     (site + size, guard), (put + size, save)):
                    ac.require(read(pc, len(expected)) == expected, f"{path}: wrong envelope handling at {pc:#x}")
                for pc, callee in ((find, "lantern_node_find_block"), (fork, "lantern_node_fork"),
                                   (put, "lantern_node_put"), (go, "lantern_node_envelope_go"), (site, name)):
                    dest, disp, operand = signed_call(isa, read, pc, int(isa == "x86_64"))
                    ac.require(dest == address(callee), f"{path}: wrong transfer to {callee}")
                sites.append(dict(caller=caller, entry=start, site=site, resume=site + size,
                                  lookup=find, fork=fork, retain=put, schedule=go,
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
