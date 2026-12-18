#!/usr/bin/env python3
"""Bind bid and optional payload extraction, boost, call, status and flag reload."""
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


FORKS = ("bellatrix", "capella", "deneb", "electra", "fulu")
CALLERS = {"lantern_produce_choice": ("lantern_node_produce_block",)}


@cache
def image(target, preset, member, name):
    code, relocs = function_image(target, preset, member, name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


# Exact caller slices, including the local conditional branches. From the
# null-bid guard, extract the SSZ message value at offset 4, 8 or 12.
# Bellatrix supplies zero. Later forks guard the engine pointer and load
# block_value at payload + 4. Four limbs per input at L+120 and L+152,
# boost at L+184 and disjoint output at L+192. Both guards skip to the
# local path. RISC-V expands the unaligned reads into byte loads.
HANDOFF = {
    ("x86_64", "bellatrix"): (
        "49837c2428000f8458010000498b742428488b46084801c68b064801c64883c604488b064889842498000000488b4608"
        "48898424a0000000488b461048898424a8000000488b461848898424b000000031c031c931d231ff48898424b8000000"
        "48898c24c000000048899424c80000004889bc24d0000000498b0c24488b898800000048898c24d8000000488dbc2498"
        "000000488db424e0000000",
        "4885c00f85bb0000004883bc24e0000000000f84ac000000498b442428"),
    ("x86_64", "capella"): (
        "49837c2428000f847a010000498b742428488b46084801c68b064801c64883c604488b064889842498000000488b4608"
        "48898424a0000000488b461048898424a8000000488b461848898424b000000031c031c931d231ff498b7424104885f6"
        "7418488b4608488d740604488b06488b4e08488b5610488b7e1848898424b800000048898c24c000000048899424c800"
        "00004889bc24d0000000498b0c24488b898800000048898c24d8000000488dbc2498000000488db424e0000000",
        "4885c00f85bb0000004883bc24e0000000000f84ac000000498b442428"),
    ("x86_64", "deneb"): (
        "49837c2428000f847d010000498b742428488b46084801c68b064801c64883c608488b064889842498000000488b4608"
        "48898424a0000000488b461048898424a8000000488b461848898424b000000031c031c931d231ff498b7424104885f6"
        "7418488b4608488d740604488b06488b4e08488b5610488b7e1848898424b800000048898c24c000000048899424c800"
        "00004889bc24d0000000498b0c24488b898800000048898c24d8000000488dbc2498000000488db424e0000000",
        "4885c00f85be0000004883bc24e0000000000f84af000000498b442428"),
    ("x86_64", "electra"): (
        "49837c2428000f8480010000498b742428488b46084801c68b064801c64883c60c488b064889842498000000488b4608"
        "48898424a0000000488b461048898424a8000000488b461848898424b000000031c031c931d231ff498b7424104885f6"
        "7418488b4608488d740604488b06488b4e08488b5610488b7e1848898424b800000048898c24c000000048899424c800"
        "00004889bc24d0000000498b0c24488b898800000048898c24d8000000488dbc2498000000488db424e0000000",
        "4885c00f85c10000004883bc24e0000000000f84b2000000498b442428"),
    ("arm64", "bellatrix"): (
        "a91640f9a90700b42a0540f92a010a8b4b0140b94a010b8b4a110091410940a9431141a9e18b0da9e3930ea9e1031faa"
        "e2031faae3031faae4031faae18b0fa9e39310a9af0240f9ef4540f9ef8f00f9e0630391e1830491",
        "e00400b5e99340f9a90400b4a91640f9"),
    ("arm64", "capella"): (
        "a91640f9890800b42a0540f92a010a8b4b0140b94a010b8b4a110091410940a9431141a9e18b0da9e3930ea9e1031faa"
        "e2031faae3031faae4031faaaa0a40f9ca0000b44b0540f94a010b8b4a110091410940a9431141a9e18b0fa9e39310a9"
        "af0240f9ef4540f9ef8f00f9e0630391e1830491",
        "e00400b5e99340f9a90400b4a91640f9"),
    ("arm64", "deneb"): (
        "a91640f9a90800b42a0540f92a010a8b4b0140b94a010b8b4a210091410940a9431141a9e18b0da9e3930ea9e1031faa"
        "e2031faae3031faae4031faaaa0a40f9ca0000b44b0540f94a010b8b4a110091410940a9431141a9e18b0fa9e39310a9"
        "af0240f9ef4540f9ef8f00f9e0630391e1830491",
        "000500b5e99340f9c90400b4a91640f9"),
    ("arm64", "electra"): (
        "a91640f9c90800b42a0540f92a010a8b4b0140b94a010b8b4a310091410940a9431141a9e18b0da9e3930ea9e1031faa"
        "e2031faae3031faae4031faaaa0a40f9ca0000b44b0540f94a010b8b4a110091410940a9431141a9e18b0fa9e39310a9"
        "af0240f9ef4540f9ef8f00f9e0630391e1830491",
        "200500b5e99340f9e90400b4a91640f9"),
    ("riscv64", "bellatrix"): (
        "83b289026386022203b382009a9203c3020083c31200a2033363730083c32200c2033363730083c33200e20333637300"
        "9a92910283c5020083ce1200a20eb3e5d50183ce2200c20eb3e5d50183ce3200e20eb3e5d50103cf420083ce5200a20e"
        "336fdf0183ce6200c20e336fdf0183ce7200e20e336fdf01021fb3e5e501aefc83c5820083ce9200a20eb3e5d50183ce"
        "a200c20eb3e5d50183ceb200e20eb3e5d50103cfc20083ced200a20e336fdf0183cee200c20e336fdf0183cef200e20e"
        "336fdf01021fb3e5e5012ee183c5020183ce1201a20eb3e5d50183ce2201c20eb3e5d50183ce3201e20eb3e5d50103cf"
        "420183ce5201a20e336fdf0183ce6201c20e336fdf0183ce7201e20e336fdf01021fb3e5e5012ee583c5820183ce9201"
        "a20eb3e5d50183cea201c20eb3e5d50183ceb201e20eb3e5d50103cfc20183ced201a20e336fdf0183cee201c20e336f"
        "df0183cef201e20e336fdf01021fb3e5e5012ee981450146814601472eed32f136f53af983b70900dc673efda8188c01",
        "45e58e626382020a83b28902"),
    ("riscv64", "capella"): (
        "83b289026382023603b382009a9203c3020083c31200a2033363730083c32200c2033363730083c33200e20333637300"
        "9a92910283c5020083ce1200a20eb3e5d50183ce2200c20eb3e5d50183ce3200e20eb3e5d50103cf420083ce5200a20e"
        "336fdf0183ce6200c20e336fdf0183ce7200e20e336fdf01021fb3e5e501aefc83c5820083ce9200a20eb3e5d50183ce"
        "a200c20eb3e5d50183ceb200e20eb3e5d50103cfc20083ced200a20e336fdf0183cee200c20e336fdf0183cef200e20e"
        "336fdf01021fb3e5e5012ee183c5020183ce1201a20eb3e5d50183ce2201c20eb3e5d50183ce3201e20eb3e5d50103cf"
        "420183ce5201a20e336fdf0183ce6201c20e336fdf0183ce7201e20e336fdf01021fb3e5e5012ee583c5820183ce9201"
        "a20eb3e5d50183cea201c20eb3e5d50183ceb201e20eb3e5d50103cfc20183ced201a20e336fdf0183cee201c20e336f"
        "df0183cef201e20e336fdf01021fb3e5e5012ee9814501468146014703b80901630a0812833888004698110883450800"
        "834e1800a20eb3e5d501834e2800c20eb3e5d501834e3800e20eb3e5d501034f4800834e5800a20e336fdf01834e6800"
        "c20e336fdf01834e7800e20e336fdf01021fb3e5e50103468800834e9800a20e3366d601834ea800c20e3366d601834e"
        "b800e20e3366d601034fc800834ed800a20e336fdf01834ee800c20e336fdf01834ef800e20e336fdf01021f3366e601"
        "83460801834e1801a20eb3e6d601834e2801c20eb3e6d601834e3801e20eb3e6d601034f4801834e5801a20e336fdf01"
        "834e6801c20e336fdf01834e7801e20e336fdf01021fb3e6e60103478801834e9801a20e3367d701834ea801c20e3367"
        "d701834eb801e20e3367d701034fc801834ed801a20e336fdf01834ee801c20e336fdf01834ef801e20e336fdf01021f"
        "3367e7012eed32f136f53af983b70900dc673efda8188c01",
        "45e58e626382020a83b28902"),
    ("riscv64", "deneb"): (
        "83b289026383023803b382009a9203c3020083c31200a2033363730083c32200c2033363730083c33200e20333637300"
        "9a92a10283c5020083ce1200a20eb3e5d50183ce2200c20eb3e5d50183ce3200e20eb3e5d50103cf420083ce5200a20e"
        "336fdf0183ce6200c20e336fdf0183ce7200e20e336fdf01021fb3e5e501aefc83c5820083ce9200a20eb3e5d50183ce"
        "a200c20eb3e5d50183ceb200e20eb3e5d50103cfc20083ced200a20e336fdf0183cee200c20e336fdf0183cef200e20e"
        "336fdf01021fb3e5e5012ee183c5020183ce1201a20eb3e5d50183ce2201c20eb3e5d50183ce3201e20eb3e5d50103cf"
        "420183ce5201a20e336fdf0183ce6201c20e336fdf0183ce7201e20e336fdf01021fb3e5e5012ee583c5820183ce9201"
        "a20eb3e5d50183cea201c20eb3e5d50183ceb201e20eb3e5d50103cfc20183ced201a20e336fdf0183cee201c20e336f"
        "df0183cef201e20e336fdf01021fb3e5e5012ee9814501468146014703b80901630a0812833888004698110883450800"
        "834e1800a20eb3e5d501834e2800c20eb3e5d501834e3800e20eb3e5d501034f4800834e5800a20e336fdf01834e6800"
        "c20e336fdf01834e7800e20e336fdf01021fb3e5e50103468800834e9800a20e3366d601834ea800c20e3366d601834e"
        "b800e20e3366d601034fc800834ed800a20e336fdf01834ee800c20e336fdf01834ef800e20e336fdf01021f3366e601"
        "83460801834e1801a20eb3e6d601834e2801c20eb3e6d601834e3801e20eb3e6d601034f4801834e5801a20e336fdf01"
        "834e6801c20e336fdf01834e7801e20e336fdf01021fb3e6e60103478801834e9801a20e3367d701834ea801c20e3367"
        "d701834eb801e20e3367d701034fc801834ed801a20e336fdf01834ee801c20e336fdf01834ef801e20e336fdf01021f"
        "3367e7012eed32f136f53af983b70900dc673efda8188c01",
        "69e58e626383020c83b28902"),
    ("riscv64", "electra"): (
        "83b289026384023a03b382009a9203c3020083c31200a2033363730083c32200c2033363730083c33200e20333637300"
        "9a92b10283c5020083ce1200a20eb3e5d50183ce2200c20eb3e5d50183ce3200e20eb3e5d50103cf420083ce5200a20e"
        "336fdf0183ce6200c20e336fdf0183ce7200e20e336fdf01021fb3e5e501aefc83c5820083ce9200a20eb3e5d50183ce"
        "a200c20eb3e5d50183ceb200e20eb3e5d50103cfc20083ced200a20e336fdf0183cee200c20e336fdf0183cef200e20e"
        "336fdf01021fb3e5e5012ee183c5020183ce1201a20eb3e5d50183ce2201c20eb3e5d50183ce3201e20eb3e5d50103cf"
        "420183ce5201a20e336fdf0183ce6201c20e336fdf0183ce7201e20e336fdf01021fb3e5e5012ee583c5820183ce9201"
        "a20eb3e5d50183cea201c20eb3e5d50183ceb201e20eb3e5d50103cfc20183ced201a20e336fdf0183cee201c20e336f"
        "df0183cef201e20e336fdf01021fb3e5e5012ee9814501468146014703b80901630a0812833888004698110883450800"
        "834e1800a20eb3e5d501834e2800c20eb3e5d501834e3800e20eb3e5d501034f4800834e5800a20e336fdf01834e6800"
        "c20e336fdf01834e7800e20e336fdf01021fb3e5e50103468800834e9800a20e3366d601834ea800c20e3366d601834e"
        "b800e20e3366d601034fc800834ed800a20e336fdf01834ee800c20e336fdf01834ef800e20e336fdf01021f3366e601"
        "83460801834e1801a20eb3e6d601834e2801c20eb3e6d601834e3801e20eb3e6d601034f4801834e5801a20e336fdf01"
        "834e6801c20e336fdf01834e7801e20e336fdf01021fb3e6e60103478801834e9801a20e3367d701834ea801c20e3367"
        "d701834eb801e20e3367d701034fc801834ed801a20e336fdf01834ee801c20e336fdf01834ef801e20e336fdf01021f"
        "3367e7012eed32f136f53af983b70900dc673efda8188c01",
        "75e58e626384020e83b28902"),
}


def wrapper(isa, preset, member):
    setup, reload = HANDOFF[isa, "electra" if member == "fulu" else member]
    return bytes.fromhex(setup), bytes.fromhex(reload)


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    os_name, isa = target.split("-")
    reports = []
    get_object = cache(archive_object)
    for path, preset, accelerated in profiles(directory, target):
        app = path.name.startswith("lantern-")
        forks = FORKS if app or all_binaries else ()
        if not forks:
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
        for member in forks:
            for prefix in (("", "lx_") if app and isa != "riscv64" else ("",)):
                profile = "lx" if prefix or accelerated else "scalar"
                obj = get_object(directory, preset, "", member, os_name, isa)
                anchor = f"lantern_{member}_node_import"

                def address(symbol):
                    if isa == "riscv64":
                        if symbol != "lantern_produce_choice":
                            return named(f"lantern_{member}_" + symbol.removeprefix("lantern_"))
                        suffix = "node_produce_block"
                        end = named(f"lantern_{member}_{suffix}")
                        return max(p for p in syms[symbol] if p < end)
                    return named(prefix + anchor) + obj.functions[symbol].offset - obj.functions[anchor].offset

                for name in CALLERS:
                    leaf = address(name)
                    sites = []
                    for caller in CALLERS[name]:
                        start = address(caller)
                        text = read(start, obj.functions[caller].size)
                        positions = slot.decoded_calls(isa, text, start, leaf)
                        ac.require(len(positions) == 1, f"{path}: wrong {caller} sites {positions}")
                        for off in sorted(positions):
                            before, after = wrapper(isa, preset, member)
                            site = start + off
                            resume = site + slot.CALL_BYTES[isa]
                            dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                            ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                                       f"{path}: wrong transfer to {name}")
                            ac.require(off >= len(before) and text[off-len(before):off] == before and
                                       (not after or read(resume, len(after)) == after), f"{path}: wrong {caller} setup or reload")
                            sites.append(dict(caller=caller, entry=start, site=site, resume=resume,
                                              displacement=disp, operand=operand.hex()))
                    body = image(target, preset, member, name)
                    ac.require(body == image(target, preset, "electra", name), f"{path}: different fork body")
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
                        stem = "produce-choice"
                        (directory / f"{stem}-{preset}-{profile}.bin").write_bytes(body)
                    entries.append(dict(name=name, profile=profile, address=leaf, bias=bias, calls=sites, member=member,
                                        body_sha256=hashlib.sha256(body).hexdigest()))
        for name in CALLERS:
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
