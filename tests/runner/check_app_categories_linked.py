#!/usr/bin/env python3
"""Bind the category matcher and the option parser to the linked common object."""
import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_app_line_base64url_linked import constant_ranges, signed, table_address
import check_node_store_slot_linked as slot
from check_get_seed_linked import function_image, profiles, signed_call
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses


ROOT = "lantern_app_categories"
OPTIONS = "lantern_app_options"


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "common", name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


# From the flag grammar, in directory order. Check every mask, length and padding byte.
NAMES = (
    (b"beacon", 1),
    (b"network", 62),
    (b"network.peer", 2),
    (b"network.discovery", 4),
    (b"network.transport", 8),
    (b"network.gossip", 16),
    (b"network.reqresp", 32),
    (b"processing", 524032),
    (b"processing.block", 256),
    (b"processing.epoch", 512),
    (b"processing.state", 1024),
    (b"processing.forkchoice", 2048),
    (b"processing.availability", 4096),
    (b"processing.gossip", 8192),
    (b"processing.engine", 16384),
    (b"processing.builder", 32768),
    (b"processing.lightclient", 65536),
    (b"processing.history", 131072),
    (b"processing.validator", 262144),
    (b"node", 2130706432),
    (b"node.resource", 16777216),
    (b"node.sync", 33554432),
    (b"node.health", 67108864),
    (b"node.pool", 134217728),
    (b"node.log", 268435456),
    (b"node.api", 536870912),
    (b"node.storage", 1073741824),
)
TABLE = b"".join(struct.pack("<QQ24s", mask, len(name), name) for name, mask in NAMES)

# Token scan and padding, row bound and arguments, then status, advance and dispatch.
LOOP = {
    "arm64": (
        "69021a8b2a011b8bea4700f9ff4b00f97b0500b4ffff0aa9ff5f00f9eba302910c0080d23f010aeb420100542d01"
        "4039bfb10071e00000549f6100f1620700546d692c388c05009129050091f6ffff17cc0600b4e94300f9ec5300f9",
        "3f000aebc2050054e14f00f9e0830291e2030391",
        "200500b5e96340f9890000b5e14f40f921a00091f3ffff17ea4b40f94a0109aaea4b00f9e92b48a93f010aeb6200"
        "005429050091d7ffff17e14b40f9b9ffff17",
    ),
    "riscv64": (
        "b3828401338392011af402f863810c0882e482e882ec93038104014e63f2620283ce0200130fc002638cee01614f"
        "637aee0b338fc3012300df01050e8502f9bf63010e0a16f0f2e0",
        "63f565082efc88009010",
        "25ed867263960200e27593858502e1bf4273336353001af88272227363f46200850251b7c2750db7",
    ),
    "x86_64": (
        "488b7c24084801df488b7424104801fe488974244848c7442450000000004839f70f84bd00000048c74424680000"
        "000048c74424700000000048c74424780000000031c94839f7731d0fb6073c2c74164883f9180f83ee0000008844"
        "0c6848ffc148ffc7ebde4885c90f84d900000048897c244048894c2460",
        "4839c60f83b80000004889742458488d7c2460488d942480000000",
        "4885c00f8598000000488b8424800000004885c0750b488b7424584883c628ebb84809442450488b7c2440488b74"
        "24484839f7730848ffc7e943ffffff488b542450e9adfeffff",
    ),
}


def table_end(isa, pc, raw):
    if isa == "x86_64":
        ac.require(raw[:3] == bytes.fromhex("488d05"), "expected LEA into RAX")
        return pc + 7 + int.from_bytes(raw[3:], "little", signed=True)
    a, b = struct.unpack("<II", raw)
    if isa == "riscv64":
        ac.require(a & 0xfff == 0x317 and b & 0xfffff == 0x30313, "expected AUIPC/ADDI into t1")
        return pc + signed(a & 0xfffff000, 32) + signed(b >> 20, 12)
    if a == 0xd503201f:
        ac.require(b & 0x9f00001f == 0x1000000a, "expected ADR into x10")
        return table_address(isa, pc, struct.pack("<II", a, b - 9))
    ac.require(a & 0x9f00001f == 0x9000000a and b & 0xffc003ff == 0x9100014a,
               "expected ADRP/ADD into x10")
    return table_address(isa, pc, struct.pack("<II", a - 9, b - 9 * 33))


def adapter(isa, text, off, start, raw, os_name):
    scan, args, after = map(bytes.fromhex, LOOP[isa])
    width = 7 if isa == "x86_64" else 8
    end = off - len(args)
    pos = end - 2 * width
    resume = off + slot.CALL_BYTES[isa]
    ac.require(pos >= len(scan) and text[pos-len(scan):pos] == scan, "category scan changed")
    ac.require(text[end:off] == args and text[resume:resume+len(after)] == after,
               "category argument or dispatch mismatch")
    lo = table_address(isa, start + pos, text[pos:pos+width])
    hi = table_end(isa, start + pos + width, text[pos+width:end])
    ac.require(lo % 8 == 0 and hi - lo == len(TABLE), "invalid category directory bounds")
    offsets = [base + lo - addr for addr, size, base in constant_ranges(raw, os_name)
               if addr <= lo and hi <= addr + size]
    ac.require(len(offsets) == 1 and raw[offsets[0]:offsets[0]+len(TABLE)] == TABLE,
               "immutable category directory mismatch")
    return dict(address=lo, end=hi, rows=len(NAMES), sha256=hashlib.sha256(TABLE).hexdigest())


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
            for name in (ROOT,):
                member = "common"
                obj = get_object(directory, preset, prefix, member, os_name, isa)
                anchor = OPTIONS

                def address(symbol):
                    if isa == "riscv64":
                        return named(symbol)
                    return named(prefix + anchor) + obj.functions[symbol].offset - obj.text_labels[prefix + anchor]

                leaf = address(name)
                sites = []
                for caller in (OPTIONS,):
                    start = named(prefix + OPTIONS)
                    extent = get_object(directory, preset, "", member, os_name, isa).functions[caller].size
                    text = read(start, extent)
                    positions = slot.decoded_calls(isa, text, start, leaf)
                    ac.require(len(positions) == 1, f"{path}: wrong {caller} sites {positions}")
                    off = positions[0]
                    site = start + off
                    resume = site + slot.CALL_BYTES[isa]
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == leaf, f"{path}: wrong transfer to {name}")
                    table = adapter(isa, text, off, start, raw, os_name)
                    sites.append(dict(table=table, caller=caller, entry=start, site=site, resume=resume,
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
