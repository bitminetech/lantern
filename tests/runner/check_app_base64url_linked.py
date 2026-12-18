#!/usr/bin/env python3
"""Bind the boot-record decoder and all production calls to executable bytes."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_active_validator_indices_link import executable_mappings
from check_get_seed_linked import function_image
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses

from check_node_store_slot_linked import decoded_calls

LEAF = "lantern_app_base64url"
ANCHOR = "lantern_app_main"
FIRST = "lantern_app_name_is"


def callers(isa):
    return {"lantern_app_boot_nodes": 1}


TARGETS = tuple(f"{os}-{isa}" for isa, systems in ac.OSES.items() for os in systems)
CALL_SIZE = {"x86_64": 5, "arm64": 4, "riscv64": 8}

# From the prefix result to the first event call. Includes input length,
# padding, group cursor, status and invalid-character exits, 512-byte limit,
# partial writes, loop back and final event headers.
# The PC-relative alphabet address between the first two spans varies.
LOOPS = {
    "arm64": (
        "e04340f9c00a00b4c0120091e13340f9211000d1e00706a9ff3b00f9e00746a9292888522928a872e93f00f9eae3"
        "01910b0080d2210100b40c144038210400d19ff50071a00000544c692b386b0500917f1100f103ffff540b0400b4"
        "e00706a9eb4700f9e0030aaa",
        "e2030291",
        "200700b5e94340f92afd58d3ca0600b5eb4740f9ec3b40f96d0500d18e010d8bdf0108f108060054ee3b00f90c03"
        "0c8bbf0100f1600100542afd50d38ac10039bf0500f1e00000542afd48d38ac50039bf0900f16000005489c90039"
        "d2ffff17e03b40f909dc009129f17d924a0180d2092b00a92b6100d11f2f01a90c0380d20c0302a9e00318aae103"
        "09aa",
    ),
    "x86_64": (
        "488b4424404885c00f8495010000498d7d04488b7424204883ee0448897c2420488974242848c744243000000000"
        "488b7c2420488b74242848c7442438414141414531c04885f6741b0fb60748ffc748ffce3c3d740e428844043849"
        "ffc04983f80472e04d85c00f849200000048897c242048897424284c89442448488d7c2438",
        "488d542440",
        "4885c00f8508010000488b442440483d000000010f83f7000000488b4c244848ffc9488b5424304c8d040a4981f8"
        "000200000f87d90000004c894424304885c9742b4189c141c1e91045884c17304883f901741988e141884c173148"
        "837c244804750a4188441732e92fffffff488b442430488d48374883e1f849890f49c747080a00000049c7471000"
        "000000488d51e84989571849c7472018000000498947284c89ff4889ce",
    ),
    "riscv64": (
        "02756301051413054a008265f1152ae02ee402e80265a265b74241419382121416ec1303810181438dc1034e0500"
        "0505fd15930ed003630ade01b30e73002380ce018503914ee3e1d3ff638403062ae02ee41ef41a85",
        "1010",
        "71ed827213d38201631a030ca273426e938ef3ff330fde01930f002063e0ef0d7ae85a9e63830e0213d302012308"
        "6e02854f638cfe0113d38200a3086e02894f6385fe0123095e0295b742659302750393f282ff23305b0029432334"
        "6b0023380b00138382fe233c6b00614323306b022334ab025a859685",
    ),
}
ALPHABET = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"
TABLE = b"".join((ALPHABET.index(x) if x in ALPHABET else 2**24).to_bytes(8, "little")
                 for x in range(256))


def signed(n, width):
    return (n ^ (1 << (width - 1))) - (1 << (width - 1))


def table_address(isa, pc, raw):
    if isa == "x86_64":
        ac.require(raw[:3] == bytes.fromhex("488d35") and len(raw) == 7, "expected LEA into RSI")
        return pc + 7 + int.from_bytes(raw[3:], "little", signed=True)
    a, b = struct.unpack("<II", raw)
    if isa == "riscv64":
        ac.require(a & 0xfff == 0x597 and b & 0xfffff == 0x58593, "expected AUIPC/ADDI into a1")
        return pc + signed(a & 0xfffff000, 32) + signed(b >> 20, 12)
    if a == 0xd503201f:
        ac.require(b & 0x9f00001f == 0x10000001, "expected ADR into x1")
        return pc + 4 + signed(((b >> 3) & 0x1ffffc) | ((b >> 29) & 3), 21)
    ac.require(a & 0x9f00001f == 0x90000001 and b & 0xffc003ff == 0x91000021,
               "expected ADRP/ADD into x1")
    page = signed(((a >> 3) & 0x1ffffc) | ((a >> 29) & 3), 21)
    return (pc & ~4095) + page * 4096 + ((b >> 10) & 4095)


def constant_ranges(data, os_name):
    if os_name == "linux":
        start, = struct.unpack_from("<Q", data, 32)
        size, count = struct.unpack_from("<HH", data, 54)
        for i in range(count):
            kind, flags, off, addr, _, length = struct.unpack_from("<IIQQQQ", data, start + i * size)
            if kind == 1 and flags in (4, 5):
                yield addr, length, off
    elif os_name == "windows":
        start, = struct.unpack_from("<I", data, 60)
        count, = struct.unpack_from("<H", data, start + 6)
        size, = struct.unpack_from("<H", data, start + 20)
        base, = struct.unpack_from("<Q", data, start + 48)
        for i in range(count):
            pos = start + 24 + size + 40 * i
            vsize, addr, length, off = struct.unpack_from("<IIII", data, pos + 8)
            flags, = struct.unpack_from("<I", data, pos + 36)
            if flags & 0xc0000000 == 0x40000000:
                yield base + addr, min(length, vsize), off
    else:
        count, = struct.unpack_from("<I", data, 16)
        pos = 32
        for _ in range(count):
            kind, size = struct.unpack_from("<II", data, pos)
            if kind == 0x19:
                addr, _, off, length, _, prot = struct.unpack_from("<QQQQII", data, pos + 24)
                if prot in (1, 5):
                    yield addr, length, off
            pos += size


def model_bytes(target, preset, name):
    code, relocs = function_image(target, preset, None, name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


def resolve(symbols, name, binary):
    found = symbols.get(name, set())
    ac.require(len(found) == 1, f"{binary}: expected one linked {name} symbol")
    return next(iter(found))


def locate(isa, read, caller, extent, name, leaf, needed, linked, check_table):
    raw = read(caller, extent)
    length = CALL_SIZE[isa]
    calls = decoded_calls(isa, raw, caller, leaf)
    names = decoded_calls(isa, raw, caller, linked(FIRST))
    events = decoded_calls(isa, raw, caller, linked("lantern_app_event_put"))
    ac.require(len(calls) == needed == len(names) == len(events) == 1, f"{name}: unexpected boot paths")
    before, args, after = map(bytes.fromhex, LOOPS[isa])
    start = names[0] + length
    pos = calls[0]
    ref = start + len(before)
    tail = pos - len(args)
    ac.require(raw[start:ref] == before and raw[tail:pos] == args and
               raw[pos+length:events[0]] == after, f"{name}: unexpected boot group or event")
    table = table_address(isa, caller + ref, raw[ref:tail])
    check_table(table)
    site = caller + pos
    return [dict(caller=name, entry=caller, site=site, resume=site+length,
                 target=leaf, table=table, event=caller+events[0])]


def check_target(directory, target, nm="llvm-nm", bodies=False, function=LEAF):
    os_name, isa = target.split("-", 1)
    profiles = ("",) if isa == "riscv64" else ("", "lx_")
    extension = ".exe" if os_name == "windows" else ""
    reports = []
    for preset in ac.PRESETS:
        app = directory / f"lantern-{preset}{extension}"
        data = app.read_bytes()
        symbols = symbol_addresses(app, nm)
        mappings = list(executable_mappings(data, os_name, isa))
        body = model_bytes(target, preset, function)

        def read(address, size):
            found = [pos + address - base for base, extent, pos in mappings
                     if base <= address and address + size <= base + extent]
            ac.require(len(found) == 1, f"{app}: no unique RX mapping for {address:#x}+{size:#x}")
            return ac.chunk(data, found[0], size)

        def check_table(address):
            offsets = [off + address - base for base, extent, off in constant_ranges(data, os_name)
                       if base <= address and address + len(TABLE) <= base + extent]
            ac.require(address % 8 == 0 and len(offsets) == 1 and
                       ac.chunk(data, offsets[0], len(TABLE)) == TABLE,
                       f"{app}: invalid base64url decode table at {address:#x}")

        entries = []
        for profile in profiles:
            obj = archive_object(directory, preset, profile, "app", os_name, isa)
            anchor = resolve(symbols, profile + ANCHOR, app)
            obj_anchor = obj.text_labels[profile + ANCHOR]

            def linked(name):
                if name == ANCHOR:
                    return anchor
                if isa == "riscv64":
                    return resolve(symbols, name, app)
                return anchor + obj.functions[name].offset - obj_anchor

            leaf = linked(function)
            ac.require(read(leaf, len(body)) == body, f"{app}: linked {profile}{function} differs")
            sites = []
            for name, needed in callers(isa).items():
                # The accelerated anchor is exported as lx_lantern_app_main.
                # On COFF its bytes may be included in the preceding symbol.
                if name == ANCHOR:
                    extent = len(obj.text) - obj_anchor
                else:
                    sym = obj.functions[name]
                    extent = min(sym.size, obj_anchor - sym.offset) if sym.offset < obj_anchor else sym.size
                sites.extend(locate(isa, read, linked(name), extent,
                                    name, leaf, needed, linked, check_table))
            first = min(leaf, *(x["site"] for x in sites))
            last = max(leaf + len(body), *(x["resume"] for x in sites))
            bias = 0
            if isa == "x86_64":
                ac.require(0 < first < last < 2**47, f"{app}: noncanonical placement")
            elif isa == "arm64":
                ac.require(leaf % 4 == 0 and all(x["resume"] % 4 == 0 for x in sites),
                           f"{app}: unaligned placement")
            else:
                bias = 0 if leaf >= 0x80000000 else 0x80000000
                ac.require(0x80000000 <= first + bias < last + bias < 0x100000000
                           and leaf % 4 == 0 and all(x["resume"] % 2 == 0 for x in sites),
                           f"{app}: outside the modeled Sail RAM")
            variant = "lx" if profile else "scalar"
            if bodies:
                (directory / f"{function.removeprefix('lantern_').replace('_', '-')}-{preset}-{variant}.bin").write_bytes(body)
            entries.append(dict(name=function, profile=variant, address=leaf, anchor=anchor, modeled_bias=bias,
                                body_sha256=hashlib.sha256(body).hexdigest(), calls=sites))
        if function in symbols:
            ac.require({x["address"] for x in entries} == symbols[function], f"{app}: unbound {function} entry")
        reports.append(dict(target=target, binary=app.name, preset=preset, bindings=entries,
                            sha256=hashlib.sha256(data).hexdigest(), executable_mappings=mappings))
    return reports


def main(function=LEAF):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--target", required=True, choices=TARGETS)
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--write-bodies", action="store_true")
    args = parser.parse_args()
    for report in check_target(args.directory, args.target, args.nm, args.write_bodies, function):
        print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
