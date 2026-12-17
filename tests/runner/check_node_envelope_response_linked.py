#!/usr/bin/env python3
"""Bind by-root envelope lookup, sampled columns, replacement and scheduling."""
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


ROOT = "lantern_node_envelope_response"
CALLERS = ("lantern_node_response",)


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


# The fixed instruction spans cover the response tag, message offset and
# root, column and fork queries, both guards, publication and the final jump.
HANDOFF = {
    "x86_64": (
        "4983fd110f8574010000488b4c2478488b41084801c88338640f855a010000488d7874",
        "4883f8ff0f844701000048894424404889942480000000b80100000048837a700074374889d7"
        "4889fe488bbb000100004801df488d9300010000488d4c2420",
        "4c8b4c2420488b7424284c89c84809f00f94c00fb6c04889442438488b942480000000488b7a40488db3d8020000"
        "4889bc24a0000000488dbc24a0000000488d9424a8000000",
        "4885c0740c48c78424a800000000000000488b8424a8000000488bbc24a00000004889442430488b942480000000"
        "488b42584889442420488b82e00000004889442428488d7c2420488d742450",
        "4885c0756b48837c2450007463488b7c2478",
        "488b942480000000488982d8000000488b4c2478488b4110488982e8000000488b4310488982f0000000"
        "48c7833018000000000000488b442450488982e0000000488b442458488942604885c0740a488b7c2440",
        "e9a0020000"),
    "arm64": (
        "df4600f1e10700544a0740f94a030a8b4b0140b97f9101f12107005440d10191",
        "1f0400b1a0060054e04300f9fb0301aa200080d2693b40f9890100b4e0031baae10300aa608240f96002008b62020491e3830191",
        "eb4746a9600111aa1f0000f1e0179f9ae03f00f9602340f961620b91e05b00f9e26300f9e0c30291e2e30291",
        "400000b4ff5f00f9e05f40f9e26340f9e03b00f9692f40f96a7340f9e92b06a9e0830191e1430291",
        "200200b5e94b40f9e90100b4e0031aaa",
        "606f00f9490b40f9697700f9690a40f9697b00f97f1a0cf9e92b49a9697300f96a3300f96a0000b4e04340f9",
        "90000014"),
    "riscv64": (
        "c54263145a1283328c00e29203e3020093034006631a7310938242070a8303a8020083a842002320030123221301"
        "03a8820083a8c200232403012326130103a8020183a8420123280301232a130103a8820183a8c201232c0301232e13010a85",
        "fd52630f550a2af0ae8c054583b20c07638402026685aa8503b504102695138604108a86",
        "826e226f33e5ee01133515002aec03b50c049385842daae8b2f08808b008",
        "11c182ec666506762ae883b28c0516e083b20c0e16e40a850c18",
        "31e5c272638402046285",
        "23bcac0c83320c0123b45c0e83b2040123b85c0e896893880883a69823b00800c27223b05c0ee27223b05c06638702000275",
        "29ac"),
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
                header, lookup, query, prepare, guard, save, advance = map(bytes.fromhex, HANDOFF[isa])
                fork = site - len(prepare) - size
                columns = fork - len(query) - size
                find = columns - len(lookup) - size
                put = site + size + len(guard)
                go = put + size + len(save)
                ac.require(start <= find - len(header) and go + size + len(advance) <= start + len(text),
                           f"{path}: envelope handling outside caller")
                for pc, expected in ((find - len(header), header), (find + size, lookup),
                                     (columns + size, query), (fork + size, prepare),
                                     (site + size, guard), (put + size, save), (go + size, advance)):
                    ac.require(read(pc, len(expected)) == expected, f"{path}: wrong envelope handling at {pc:#x}")
                for pc, callee in ((find, "lantern_node_find_block"), (fork, "lantern_node_fork"),
                                   (columns, "lantern_node_columns_held"),
                                   (put, "lantern_node_put"), (go, "lantern_node_envelope_go"), (site, name)):
                    dest, disp, operand = signed_call(isa, read, pc, int(isa == "x86_64"))
                    ac.require(dest == address(callee), f"{path}: wrong transfer to {callee}")
                sites.append(dict(caller=caller, entry=start, site=site, resume=site + size,
                                  lookup=find, columns=columns, fork=fork, retain=put, schedule=go,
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
