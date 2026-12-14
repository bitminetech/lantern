#!/usr/bin/env python3
"""Bind the histogram instructions, immutable bounds, and app transfer in linked products."""

import argparse
from decimal import Decimal
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_active_validator_indices_link import executable_mappings
from check_db_size_linked import call_target
from check_get_seed_linked import profiles, sign_extend
from check_seen_size_linked import archive_object

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "generator"))
from metrics import BOUNDS, BOUND_ORDER

LEAF = "lantern_metrics_observe"
CALLER = "lantern_app_met_obs"
TABLES = ("metrics_bounds", "metrics_bound_values")


def readonly_mappings(data, os_name):
    """File-backed constant ranges with read permission and without write permission."""
    if os_name == "linux":
        phoff, = ac.unpack("<Q", data, 32)
        entsize, count = ac.unpack("<HH", data, 54)
        for i in range(count):
            kind, flags, offset, address, _, size, _, _ = ac.unpack("<II6Q", data, phoff + entsize * i)
            if kind == 1 and flags == 4:
                yield address, size, offset
    elif os_name == "windows":
        peoff, = ac.unpack("<I", data, 60)
        _, count, _, _, _, optional_size, _ = ac.unpack("<HHIIIHH", data, peoff + 4)
        optional = peoff + 24
        imagebase, = ac.unpack("<Q", data, optional + 24)
        for i in range(count):
            _, vsize, rva, size, offset, *_, flags = ac.unpack("<8s6I2HI", data, optional + optional_size + i * 40)
            if flags & 0xe0000000 == 0x40000000:
                yield imagebase + rva, min(size, vsize), offset
    else:
        count, = ac.unpack("<I", data, 16)
        offset = 32
        for _ in range(count):
            command, command_size = ac.unpack("<II", data, offset)
            if command == 0x19:
                _, address, _, fileoff, length, _, perm, sections, _ = ac.unpack("<16s4Q4I", data, offset + 8)
                if perm & 6 == 4:
                    for i in range(sections):
                        name, _, first, size, at, *_ = ac.unpack("<16s16sQQ8I", data, offset + 72 + 80 * i)
                        if name.rstrip(b"\0") == b"__const":
                            ac.require(address <= first <= first + size <= address + length and
                                       at == fileoff + first - address, "bad Mach-O constant mapping")
                            yield first, size, at
            offset += command_size


def mapped_reader(data, mappings, path):
    def read(address, size):
        found = [offset + address - start for start, length, offset in mappings
                 if start <= address and address + size <= start + length]
        ac.require(len(found) == 1, f"{path}: no unique mapping at {address:#x}+{size:#x}")
        return ac.chunk(data, found[0], size)
    return read


def linked_symbols(path, nm):
    result = {}
    for line in subprocess.check_output([nm, "--defined-only", path], text=True).splitlines():
        row = line.split()
        if len(row) == 3 and row[1] in "TtRrSs":
            result.setdefault(row[2].removeprefix("_"), set()).add(int(row[0], 16))
    return result


@lru_cache(None)
def model_image(os_name, isa, preset):
    _, source, images, relocs, variants = ac.parse_lean_image(ac.lean_image_path(ac.ROOT, isa, LEAF), isa)
    ac.require(source == "common", "metrics observer is missing its common image")
    index, = [i for os, p, fork, i in variants if os in (None, os_name) and p == preset and fork is None]
    return images[index], relocs[index]


def relocation_base(isa, entry, actual):
    """Solve the actual two signed PC-relative calculations and mask their immediate fields."""
    targets = []
    normalized = bytearray(actual)
    if isa == "x86_64":
        for off in (0x14, 0x27):
            disp, = ac.unpack("<i", actual, off)
            targets.append(entry + off + 4 + disp)
            struct.pack_into("<I", normalized, off, 0)
    elif isa == "arm64":
        for off in (0x18, 0x2c):
            upper, lower = ac.unpack("<II", actual, off)
            imm21 = ((upper >> 29) & 3) | (((upper >> 5) & 0x7ffff) << 2)
            targets.append(((entry + off) & ~4095) + sign_extend(imm21, 21) * 4096 + ((lower >> 10) & 4095))
            struct.pack_into("<II", normalized, off, upper & 0x9f00001f, lower & 0xffc003ff)
    else:
        for off in (0x18, 0x2e):
            upper, lower = ac.unpack("<II", actual, off)
            targets.append(entry + off + sign_extend(upper & 0xfffff000, 32) + sign_extend(lower >> 20, 12))
            struct.pack_into("<II", normalized, off, upper & 0xfff, lower & 0xfffff)
        for off, dest in ((0x3c, 0x4e), (0x44, 0x4e)):
            word, = ac.unpack("<I", actual, off)
            disp = ((word >> 31) << 12) | ((word >> 25 & 63) << 5) | ((word >> 8 & 15) << 1) | ((word >> 7 & 1) << 11)
            ac.require(off + sign_extend(disp, 13) == dest, "incorrect RV64 loop branch")
            struct.pack_into("<I", normalized, off, word & 0x01fff07f)
        word, = ac.unpack("<H", actual, 0x4c)
        disp = ((word >> 12 & 1) << 11) | ((word >> 11 & 1) << 4) | ((word >> 9 & 3) << 8)
        disp |= ((word >> 8 & 1) << 10) | ((word >> 7 & 1) << 6) | ((word >> 6 & 1) << 7)
        disp |= ((word >> 3 & 7) << 1) | ((word >> 2 & 1) << 5)
        ac.require(0x4c + sign_extend(disp, 12) == 0x3c, "incorrect RV64 loop back edge")
        struct.pack_into("<H", normalized, 0x4c, word & 0xe003)
    return tuple(targets), bytes(normalized)


RELOCATIONS = {
    "x86_64": [(0x14, TABLES[0], "rel32"), (0x27, TABLES[1], "rel32")],
    "arm64": [(0x18, TABLES[0], "adrp"), (0x1c, TABLES[0], "add_lo12"),
              (0x2c, TABLES[1], "adrp"), (0x30, TABLES[1], "add_lo12")],
    "riscv64": [(0x18, TABLES[0], "R_RISCV_PCREL_HI20"), (0x1c, ".local+0x18", "R_RISCV_PCREL_LO12_I"),
                (0x2e, TABLES[1], "R_RISCV_PCREL_HI20"), (0x32, ".local+0x2e", "R_RISCV_PCREL_LO12_I"),
                (0x3c, ".local+0x4e", "R_RISCV_BRANCH"), (0x44, ".local+0x4e", "R_RISCV_BRANCH"),
                (0x4c, ".local+0x3c", "R_RISCV_RVC_JUMP")],
}


def check_tables(read, symbols, addresses):
    descriptors, limits = addresses
    ac.require(descriptors % 8 == limits % 8 == 0 and descriptors + 80 == limits,
               "unexpected alignment or span of the two bounds tables")
    for name, address in zip(TABLES, addresses):
        ac.require(address in symbols.get(name, ()), f"effective address does not resolve to {name}")
    texts = max(address for address in symbols["metrics_texts"] if address < descriptors)
    descriptor_data = read(descriptors, 80)
    limits_data = read(limits, 832)
    first = 0
    for selector, name in enumerate(BOUND_ORDER):
        unit, decimal_bounds = BOUNDS[name]
        actual = ac.unpack("<IIII", descriptor_data, 16 * selector)
        ac.require(actual == (len(decimal_bounds), int(unit == "ticks"), first, 0), f"invalid {name} descriptor")
        for j, decimal_bound in enumerate(decimal_bounds):
            value, offset, length = ac.unpack("<QII", limits_data, 16 * (first + j))
            expected = j if unit == "ticks" else int(Decimal(decimal_bound) * 1000000)
            ac.require(value == expected, f"wrong {name} bound {j}: {value}")
            ac.require(texts + offset + length <= descriptors and
                       read(texts + offset, length) == decimal_bound.encode("ascii"),
                       f"wrong text binding for {name} bound {j}")
        first += len(decimal_bounds)
    ac.require(first * 16 == len(limits_data), "unexpected bounds table extent")
    return descriptor_data + limits_data


# The app-metrics bridge spills selector and value, calculates the field address
# from the app pointer and field offset, then restores the caller after return.
CALLER_BODY = {
    "x86_64": ("4883ec18488934244889542408488dbc3b383800004889e6488d542408", "4883c418c3"),
    "arm64": ("fd7bbea9fd030091e10b01a9100787d26902108b2001008be1430091e2630091", "fd7bc2a8c0035fd6"),
    "riscv64": ("011106e82ee032e4916893888883b382140116958a853000", "c26005618280"),
}

@lru_cache(None)
def caller_image(directory, preset, prefix, os_name, isa):
    obj = archive_object(directory, preset, prefix, "app", os_name, isa)
    section = ac.normalize_slice(obj, CALLER)
    (offset, target, kind), = section.relocations
    ac.require(target == prefix + LEAF, f"{CALLER}: incorrect direct callee")
    return section.bytes, offset, kind


def bind_caller(directory, preset, prefix, os_name, isa, leaf, read, symbols, data, mappings):
    expected, offset, kind = caller_image(directory, preset, prefix, os_name, isa)
    imm_size = 8 if isa == "riscv64" else 4
    prologue, epilogue = map(bytes.fromhex, CALLER_BODY[isa])
    opcode_size = 1 if isa == "x86_64" else 0
    ac.require(offset == len(prologue) + opcode_size and expected[:len(prologue)] == prologue
               and expected[offset + imm_size:] == epilogue,
               f"{CALLER}: archive argument setup or frame differs from the verified bridge")
    candidates = symbols.get(CALLER, set())
    if not candidates:
        prologue = expected[:offset]
        for start, length, fileoff in mappings:
            cursor = data.find(prologue, fileoff, fileoff + length)
            while cursor >= 0:
                candidates.add(start + cursor - fileoff)
                cursor = data.find(prologue, cursor + 1, fileoff + length)
    matching = []
    for address in candidates:
        actual = read(address, len(expected))
        if actual[:offset] != expected[:offset] or actual[offset + imm_size:] != expected[offset + imm_size:]:
            continue
        site, resume, destination = call_target(read, isa, address + offset, kind)
        if destination == leaf:
            matching.append(dict(entry=address, call=site, resume=resume, body=actual.hex()))
    ac.require(len(matching) == 1, f"no unique linked {CALLER} transfer to {prefix}{LEAF}")
    return matching[0]


def check(path, target, preset, directory, nm, bodies):
    os_name, isa = target.split("-", 1)
    data = path.read_bytes()
    mappings = list(executable_mappings(data, os_name, isa))
    read_code = mapped_reader(data, mappings, path)
    read_tables = mapped_reader(data, list(readonly_mappings(data, os_name)), path)
    symbols = linked_symbols(path, nm)
    executable = path.name.startswith("lantern-")
    prefixes = ("", "lx_") if executable and isa != "riscv64" else ("",)
    expected, relocations = model_image(os_name, isa, preset)
    ac.require(relocations == RELOCATIONS[isa], f"{isa}: unexpected registered relocation map")
    bindings = []
    for prefix in prefixes:
        entry, = symbols[prefix + LEAF]
        fetch_size = len(expected) + (2 if isa == "riscv64" and len(expected) % 4 == 2 else 0)
        actual = read_code(entry, fetch_size)
        tables, normalized = relocation_base(isa, entry, actual[:len(expected)])
        ac.require(normalized == expected, f"{path}: changed instructions for {prefix}{LEAF}")
        table_bytes = check_tables(read_tables, symbols, tables)
        bias = 0x80000000 if isa == "riscv64" and entry < 0x80000000 else 0
        if isa == "riscv64":
            ac.require(entry % 4 == 0, "RISC-V entry must align the final compressed return fetch")
            ac.require(0x80000000 <= min(entry + bias, tables[0] + bias) and
                       max(entry + bias + fetch_size, tables[1] + bias + 832) <= 0x100000000,
                       "linked code or tables outside Sail RAM after uniform rebasing")
            ac.require(relocation_base(isa, entry + bias, actual)[0] == tuple(a + bias for a in tables),
                       "uniform rebasing changed the effective table displacements")
        if isa == "arm64":
            ac.require(entry % 4 == 0, "unaligned ARM64 entry")
        if isa == "x86_64":
            ac.require(max(entry + fetch_size, tables[1] + 832) <= 2**47, "noncanonical x86 linked range")
        record = dict(profile="lx" if prefix else "scalar", entry=entry, fetch_size=fetch_size,
                      descriptors=tables[0], limits=tables[1], model_bias=bias,
                      body_sha256=hashlib.sha256(actual).hexdigest(), tables_sha256=hashlib.sha256(table_bytes).hexdigest())
        if executable:
            record["caller"] = bind_caller(directory, preset, prefix, os_name, isa, entry, read_code,
                                           symbols, data, mappings)
            if bodies:
                label = f"{target}-{preset}-{record['profile']}"
                (bodies / f"{label}.text").write_bytes(actual)
                (bodies / f"{label}.rodata").write_bytes(table_bytes)
                (bodies / f"{label}.map").write_text(f"{entry} {tables[0]}\n", encoding="ascii")
        bindings.append(record)
    return dict(binary=str(path), binary_sha256=hashlib.sha256(data).hexdigest(),
                target=target, preset=preset, bindings=bindings)


def literal(value, width):
    return f"0x{value:x}#{width}"


def table_operands(isa, record, actual):
    bias = record["model_bias"]
    entry = record["entry"] + bias
    if isa == "x86_64":
        for off in (0x14, 0x27):
            displacement, = ac.unpack("<I", actual, off)
            yield f"x86Address {literal(entry + off + 4, 64)} {literal(displacement, 32)}"
    else:
        offsets = (0x18, 0x2c) if isa == "arm64" else (0x18, 0x2e)
        decoder = "armAddress" if isa == "arm64" else "rvAddress"
        for off in offsets:
            upper, lower = ac.unpack("<II", actual, off)
            yield f"{decoder} {literal(entry + off, 64)} {literal(upper, 32)} {literal(lower, 32)}"


def caller_operand(isa, record):
    bias = record["model_bias"]
    caller = record["caller"]
    code = bytes.fromhex(caller["body"])
    call, resume = caller["call"], caller["resume"]
    off = call - caller["entry"]
    if isa == "x86_64":
        displacement, = ac.unpack("<I", code, off + 1)
        return f"x86Address {literal(resume + bias, 64)} {literal(displacement, 32)}", 5
    if isa == "arm64":
        word, = ac.unpack("<I", code, off)
        return f"armCall {literal(call + bias, 64)} {literal(word, 32)}", 4
    upper, lower = ac.unpack("<II", code, off)
    return f"rvCall {literal(call + bias, 64)} {literal(upper, 32)} {literal(lower, 32)}", 8


def model_text_proof(isa, leaf, name, record, text):
    """Produce an equality to the exact instruction bytes used by the machine proof."""
    base = record["entry"] + record["model_bias"]
    if isa == "x86_64":
        descriptors, limits = record["descriptors"], record["limits"]
        model = (f"({leaf}.linkedCode {literal(base, 64)}"
                 f" ⟨.mainnet, 0, 0, 0, {descriptors}, {limits}, .default⟩).data")
        words = [f"0x{b:02x}" for b in text]
    elif isa == "arm64":
        relocated = [literal(ac.unpack("<I", text, off)[0], 32) for off in (24, 28, 44, 48)]
        model = f"{leaf}.linkWords ⟨" + ", ".join(relocated) + "⟩"
        words = [literal(w, 32) for (w,) in struct.iter_unpack("<I", text)]
    else:
        words = [f"0x{b:02x}" for b in text]
        operands = [ac.unpack("<I", text, off)[0] >> shift
                    for off, shift in ((24, 12), (28, 20), (46, 12), (50, 20))]
        immediates = ", ".join(literal(v, w) for v, w in zip(operands, (20, 12, 20, 12)))
        model = f"{leaf}.linkedBytes ⟨{immediates}⟩"
    lines = [f"theorem {name}_code : {model} = #["]
    for i in range(0, len(words), 8):
        suffix = "," if i + 8 < len(words) else ""
        lines.append("  " + ", ".join(words[i:i + 8]) + suffix)
    return lines + ["] := by decide", ""]


def write_lean(path, target, records, bodies):
    isa = target.split("-", 1)[1]
    prefix = target.replace("-", "_")
    module = {"x86_64": "X86_64", "arm64": "ARM64", "riscv64": "RISCV64"}[isa]
    leaf = f"Lantern.Proofs.{module}.lantern_metrics_observe"
    lines = ["import LanternProofs.MetricsObserve.Linked",
             f"import LanternProofs.{module}.lantern_metrics_observe.Execution", "",
             f"namespace Lantern.Proofs.MetricsObserve.Linked.{prefix}", "",
             "set_option maxRecDepth 8192", "set_option maxHeartbeats 5000000", ""]
    tables = {}
    for product in records:
        for record in product["bindings"]:
            if "caller" not in record:
                continue
            label = f"{target}-{product['preset']}-{record['profile']}"
            name = label.removeprefix(target + "-").replace("-", "_")
            actual = (bodies / f"{label}.text").read_bytes()
            lines += model_text_proof(isa, leaf, name, record, actual)
            data = (bodies / f"{label}.rodata").read_bytes()
            if data not in tables:
                table = f"tables_{len(tables)}"
                tables[data] = table
                lines += [f"def {table} : ByteArray :=", "  ⟨#["]
                for i in range(0, len(data), 16):
                    tail = "," if i + 16 < len(data) else ""
                    lines.append("    " + ", ".join(f"0x{b:02x}" for b in data[i:i + 16]) + tail)
                lines += ["  ]⟩", f"theorem {table}_bound : BindsTables {table} := by decide", ""]
            bias = record["model_bias"]
            for index, (field, term) in enumerate(zip(("descriptors", "limits"), table_operands(isa, record, actual))):
                dest = literal(record[field] + bias, 64)
                lines += [f"theorem {name}_table_{index} : {term} = {dest} := by decide"]
            term, length = caller_operand(isa, record)
            caller = record["caller"]
            site, resume = literal(caller["call"] + bias, 64), literal(caller["resume"] + bias, 64)
            entry = literal(record["entry"] + bias, 64)
            lines += [f"theorem {name}_call : {term} = {entry} := by decide",
                      f"theorem {name}_resume : {site} + {literal(length, 64)} = {resume} := by decide", ""]
    lines += [f"end Lantern.Proofs.MetricsObserve.Linked.{prefix}", ""]
    path.write_text("\n".join(lines), encoding="utf-8")


def check_target(directory, target, nm="llvm-nm", bodies=None):
    return [check(path, target, preset, directory, nm, bodies)
            for path, preset, _ in profiles(directory, target)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--target", required=True)
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--report", required=True, type=Path)
    parser.add_argument("--bodies", type=Path)
    parser.add_argument("--lean", type=Path, help="write kernel-checkable production address receipts")
    args = parser.parse_args()
    if args.lean and not args.bodies:
        parser.error("--lean requires the checked body directory provided by --bodies")
    if args.bodies:
        args.bodies.mkdir(parents=True, exist_ok=True)
    records = check_target(args.directory, args.target, args.nm, args.bodies)
    args.report.write_text(json.dumps(records, indent=2) + "\n", encoding="utf-8")
    if args.lean:
        write_lean(args.lean, args.target, records, args.bodies)
    print(f"{args.target}: {sum(len(r['bindings']) for r in records)} linked histogram bodies in {len(records)} binaries")


if __name__ == "__main__":
    main()
