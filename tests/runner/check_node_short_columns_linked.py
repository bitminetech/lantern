#!/usr/bin/env python3
"""Bind both mask halves, the peer filter and the two short-column loops."""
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


ROOT = "lantern_node_short_columns"
CALLERS = ("lantern_node_enr", "lantern_node_lookup")


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    return code


# The six spans surround the slot, fork, eligibility and two mask calls.
# Include the caller's port save/restore, scratch, loop and result transfers.
HANDOFF = {
    ("x86_64", "lantern_node_enr"): (
        "488b44240848898424980000004889ef4889bc24f80000004889b424000100004c898424080100004c898c24"
        "10010000488d7f08488db424f0000000",
        "4885c0740c48c78424f000000000000000488b8424f0000000488bbc24f8000000488bb424000100004c8b84"
        "24080100004c8b8c241001000048898424e00000004889c7488db3d80200004889bc2420010000488dbc2420"
        "010000488d942428010000",
        "4885c0740c48c784242801000000000000488b842428010000488bbc24200100004883f8060f82980100004c"
        "89a424f00000004c89ac24f8000000488b0c2448898c240001000048c704240000000048c744240800000000"
        "488b83b80100004889442410488b83c001000048894424184c8bab800000004c8b63784901dc4d85ed0f840e"
        "01000049f7442410040000000f84f00000004c89e7488db424e0000000488d9424e8000000",
        "4885c00f85ea000000488b8424e80000004885c00f84be000000488b04244889842408010000498b8c24b000"
        "000048898c2410010000488b4424104889842418010000488dbc2408010000488db42420010000",
        "4885c00f8592000000488b84242001000048890424488b8424280100004889442410488b4424084889842408"
        "010000498b8c24b800000048898c2410010000488b4424184889842418010000488dbc2408010000488db424"
        "20010000",
        "4885c07535488b8424200100004889442408488b84242801000048894424184981c4f000000049ffcde9e9fe"
        "ffff488b442410488b542418eb0431c031d24c8ba424f00000004c8bac24f8000000488b8c24000100004889"
        "0c24eb0431c031d2488b8c249800000048894c240848898424800000004889942488000000",
    ),
    ("x86_64", "lantern_node_lookup"): (
        "4889ef48897c243848897424404c894424484c894c2450488d7f08488d742430",
        "4885c0740948c744243000000000488b442430488b7c2438488b7424404c8b4424484c8b4c24504889442420"
        "4889c7488db3d802000048897c2460488d7c2460488d542468",
        "4885c0740948c744246800000000488b442468488b7c24604883f8060f824f0100004c896424304c896c2438"
        "488b0c2448894c244048c704240000000048c744240800000000488b83b80100004889442410488b83c00100"
        "0048894424184c8bab800000004c8b63784901dc4d85ed0f84d700000049f7442410040000000f84b9000000"
        "4c89e7488d742420488d542428",
        "4885c00f85b9000000488b4424284885c00f8490000000488b04244889442448498b8c24b000000048894c24"
        "50488b4424104889442458488d7c2448488d742460",
        "4885c07577488b44246048890424488b4424684889442410488b4424084889442448498b8c24b80000004889"
        "4c2450488b4424184889442458488d7c2448488d742460",
        "4885c0752f488b4424604889442408488b44246848894424184981c4f000000049ffcde920ffffff488b4424"
        "10488b542418eb0431c031d24c8b6424304c8b6c2438488b4c244048890c24eb0431c031d248890424488954"
        "2408",
    ),
    ("arm64", "lantern_node_enr"): (
        "fa6f00f9e00314aae19f00f9eba300f9eca700f9edab00f9eeaf00f900200091e1c30491",
        "400000b4ff9b00f9e09b40f9e19f40f9eba340f9eca740f9edab40f9eeaf40f9e09300f961620b91e0b300f9"
        "e2bb00f9e0830591e2a30591",
        "400000b4ffb700f9e0b740f9e2bb40f91f1800f1e3050054f55b13a9f9a300f9190080d21a0080d27bf25ba9"
        "753e40f9764240f97502158bd60300b4a90a40f93f017ef200030054e00315aae1830491e2a30491",
        "200300b5e09740f9200200b4a95a40f9f9a714a9fbaf00f9e0230591e1830591",
        "000200b5f96f56a9a95e40f9faa714a9fcaf00f9e0230591e1830591",
        "000100b5fa7356a9b5c20391d60600d1e3ffff17e0031baae1031caa03000014000080d2010080d2f55b53a9"
        "f9a340f903000014000080d2010080d2fa6f40f9e0070ca9",
    ),
    ("arm64", "lantern_node_lookup"): (
        "e00314aae13f00f9eb4300f9ec4700f9ed4b00f9ee4f00f900200091e1c30191",
        "400000b4ff3b00f9e03b40f9e13f40f9eb4340f9ec4740f9ed4b40f9ee4f40f9e03300f961620b91e05300f9"
        "e25b00f9e0830291e2a30291",
        "400000b4ff5700f9e05740f9e25b40f91f1800f1e3050054f55b07a9f94300f9190080d21a0080d27bf25ba9"
        "753e40f9764240f97502158bd60300b4a90a40f93f017ef200030054e00315aae1830191e2a30191",
        "200300b5e03740f9200200b4a95a40f9f9a708a9fb4f00f9e0230291e1830291",
        "000200b5f96f4aa9a95e40f9faa708a9fc4f00f9e0230291e1830291",
        "000100b5fa734aa9b5c20391d60600d1e3ffff17e0031baae1031caa03000014000080d2010080d2f55b47a9"
        "f94340f903000014000080d2010080d2f90300aafa0301aa",
    ),
    ("riscv64", "lantern_node_enr"): (
        "e2fc4a85aeedf2f1f6f5faf921058c09",
        "11c182e94e65ee650e7eae7e4e7faae19385842d2ae232ea08023002",
        "11c102e6326552669942636b5508cee9d2eddef1814b014c83bc841b03bd041c03ba040883b98407a6996302"
        "0a0683b2090193f24200638802044e858c01b001",
        "31e52e650dcd83b2090bdef596f9e6fda8110c02",
        "05e9926bb26c83b2890be2f596f9eafda8110c02",
        "11e9126c326d9389090f7d1a79bf6685ea8519a001458145ce696e6a8e7b19a001458145667caaf0aef4",
    ),
    ("riscv64", "lantern_node_lookup"): (
        "4a852eec72f076f47af821050c08",
        "11c102e84265e265027ea27e427f2ae09385842daae0b2e88800b000",
        "11c182e4266546669942636b55084ee852ec5ef0814b014c83bc841b03bd041c03ba040883b98407a6996302"
        "0a0683b2090193f24200638802044e858a853000",
        "31e522650dcd83b2090b5ef416f866fc28108c00",
        "05e9866ba66c83b2890b62f416f86afc28108c00",
        "11e9066c266d9389090f7d1a79bf6685ea8519a001458145c269626a827b19a001458145aa8b2e8c",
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
                spans = list(map(bytes.fromhex, HANDOFF[isa, caller]))
                targets = ("lantern_node_store_slot", "lantern_node_fork", "lantern_node_peer_serves", name, name)
                cursor = text.find(spans[0])
                ac.require(cursor >= 0 and text.count(spans[0]) == 1, f"{path}: missing {caller} clock setup")
                halves = []
                for span, callee in zip(spans, targets):
                    ac.require(text[cursor:cursor+len(span)] == span, f"{path}: wrong {caller} setup for {callee}")
                    cursor += len(span)
                    site = start + cursor
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == address(callee), f"{path}: wrong {caller} transfer to {callee}")
                    if callee == name:
                        halves.append(cursor)
                    cursor += size
                    sites.append(dict(caller=caller, callee=callee, entry=start, site=site, resume=start + cursor,
                                      displacement=disp, operand=operand.hex()))
                ac.require(text[cursor:cursor+len(spans[-1])] == spans[-1], f"{path}: wrong {caller} loop exit")
                ac.require(slot.decoded_calls(isa, text, start, leaf) == halves, f"{path}: wrong mask calls")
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
