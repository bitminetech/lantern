#!/usr/bin/env python3
"""Bind the base64url encoder and all production calls to executable bytes."""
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

LEAF = "lantern_app_line_base64url"
ANCHOR = "lantern_app_main"
TEXT = "lantern_app_line_text"


def callers(isa):
    return {"lantern_app_discv5": 2}


TARGETS = tuple(f"{os}-{isa}" for isa, systems in ac.OSES.items() for os in systems)
CALL_SIZE = {"x86_64": 5, "arm64": 4, "riscv64": 8}

# Each record path takes up to three bytes into a zero-filled group, saves
# its cursor, handles status and appends exactly n+1 bytes before looping.
# The PC-relative alphabet address between the first two spans varies.
LOOPS = {
    "arm64": (
        "80620091810a40f9e00706a9e00746a9410400b4090080d20a0080d25f0d00f162010054410100b40b1440382104"
        "00d14cf17dd30d0280d2ac010ccb6b21cc9a29010baa4a050091f5ffff17e00706a9e92b07a9e0c30191",
        "e2030291",
        "800100b5e13f40f921040091e00302910908409200f07d92100c82d26202108b49043ea9418000d1",
        "deffff17",
    ),
    "x86_64": (
        "488d7d18488b751048897c24204889742428488b7c2420488b7424284885f60f84970000004531c04531c94983f9"
        "0373284885f674230fb60748ffc748ffce4a8d0ccd0000000048f7d94883c11048d3e04909c049ffc1ebd248897c"
        "242048897424284c894424304c894c2438488d7c2430",
        "488d542440",
        "4885c07534488b74243848ffc6488d7c24404889f883e0074883e7f8488d9360100000488942e0488972e8488d72"
        "e0",
        "e956ffffff",
    ),
    "riscv64": (
        "13058901833509012ae02ee40265a265bdc9814201438d436372730285c1834305000505fd15131e3300c14e338e"
        "ce41b393c301b3e272000503f1bf2ae02ee416e81aec0808",
        "1010",
        "1de5e2658505081093727500619985689388080633861401233056fe2334b6fe930506fe",
        "61b7",
    ),
}
ALPHABET = b"".join(x.to_bytes(8, "little") for x in
                    b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_")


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
    texts = decoded_calls(isa, raw, caller, linked(TEXT))
    ac.require(len(calls) == needed == 2 and len(texts) == 4, f"{name}: unexpected record paths")
    before, args, after, back = map(bytes.fromhex, LOOPS[isa])
    sites = []
    for index, pos in enumerate(calls):
        start = texts[2 * index] + length
        append = texts[2 * index + 1]
        ref = start + len(before)
        tail = pos - len(args)
        loop = append + length
        ac.require(raw[start:ref] == before and raw[tail:pos] == args and
                   raw[pos+length:append] == after and raw[loop:loop+len(back)] == back,
                   f"{name}: unexpected group load, call, output length or repeat")
        table = table_address(isa, caller + ref, raw[ref:tail])
        check_table(table)
        site = caller + pos
        sites.append(dict(caller=name, entry=caller, site=site, resume=site+length,
                          target=leaf, alphabet=table, append=caller+append))
    return sites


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
                       if base <= address and address + len(ALPHABET) <= base + extent]
            ac.require(address % 8 == 0 and len(offsets) == 1 and
                       ac.chunk(data, offsets[0], len(ALPHABET)) == ALPHABET,
                       f"{app}: invalid base64url alphabet at {address:#x}")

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
