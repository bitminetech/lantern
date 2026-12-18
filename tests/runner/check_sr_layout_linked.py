#!/usr/bin/env python3
"""Check the cache layout leaf, descriptor tables and all three calls at its linked address."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
import check_node_store_slot_linked as slot
from check_get_seed_linked import function_image, profiles, signed_call, sign_extend
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader, readonly_mappings
from check_sha256_short_linked import symbol_addresses

from check_sha256_at_linked import patch_local
from functools import cache
import struct

LEAF = "lantern_sr_layout"

# The two cache entry points. T denotes the address of the linked descriptor
# table, C the call to the layout leaf. All other bytes must match exactly.
CALLERS = {
    "x86_64": (
        "4883ec184889f2 T 31c9 C 4883c418c3",
        "4883ec2848893c244889742408 T 488d54241031c9 C "
        "488b3c24488b742408488b4424104839067229488b074889460848c7461000000000488d4e18 "
        "T 488d542410 C 4883c428c3b8010000004883c428c3"),
    "arm64": (
        "fd7bbea9fd030091e20301aa T 030080d2 C fd7bc2a8c0035fd6",
        "fd7bbda9fd030091e00701a9 T e2830091030080d2 C "
        "e00741a9e91340f92a0040f95f0109eb63010054090040f9290400f93f0800f923600091 "
        "T e2830091 C fd7bc3a8c0035fd6200080d2fd7bc3a8c0035fd6"),
    "riscv64": (
        "011106e82e86 T 8146 C c26005618280",
        "797106f02ae02ee4 T 10088146 C "
        "0265a26583b20500426363e662028332050023b4550023b8050093868501 "
        "T 1008 C 8270456182800545827045618280"),
}


@cache
def descriptors(preset, gloas):
    slots, history, mixes, slashings, votes, withdrawals, ptc = (
        (32, 8192, 65536, 8192, 64, 16, 512) if preset == "mainnet" else (8, 64, 64, 64, 4, 4, 16))
    fields = [(0, 0, n, w) for n, w in [(history, 0), (history, 0), (mixes, 0), (slashings//4, 0),
               (4096, 0), (votes*slots, 72), (65536, 64)]]
    registry = [(0, 0, 0, 128)] + [(3, 2, 0, 0)]*2 + [(31, 5, 0, 0)]*2
    pending = [(0, 0, 262144, 192), (0, 0, 65536, 24), (0, 0, 65536, 16)]
    lookahead = [(0, 0, slots//2, 0)]
    if gloas:
        fields += lookahead + [(0, 0, 2*slots, 56), (0, 0, 3*slots, ptc*8)]
        lists = registry + pending + [(0, 0, 65536, 96), (0, 0, 65536, 40), (0, 0, withdrawals, 48)]
    else:
        fields = registry + fields + pending + lookahead
        lists = []
    rows = [(*field, 0, 2**40) for field in fields]
    rows += [(*field, (4**k-1)//3, 4**k) for field in lists for k in range(14)]
    return struct.pack("<3Q", 24+48*len(rows), 0, 0) + b"".join(struct.pack("<6Q", *row) for row in rows)


def address(isa, read, pc):
    if isa == "x86_64":
        ac.require(read(pc, 3).hex() == "488d35", "expected LEA rsi")
        return pc + 7 + struct.unpack("<i", read(pc+3, 4))[0]
    hi, lo = struct.unpack("<II", read(pc, 8))
    if isa == "riscv64":
        ac.require(hi & 0xfff == 0x597 and lo & 0xfffff == 0x58593, "expected AUIPC/ADDI a1")
        return pc + sign_extend(hi & 0xfffff000, 32) + sign_extend(lo >> 20, 12)
    if hi == 0xd503201f and lo & 0x9f00001f == 0x10000001:
        return pc + 4 + sign_extend(((lo >> 5 & 0x7ffff) << 2) | (lo >> 29 & 3), 21)
    ac.require(hi & 0x9f00001f == 0x90000001 and lo & 0xffc003ff == 0x91000021,
               "expected ADRP/ADD x1")
    pages = sign_extend(((hi >> 5 & 0x7ffff) << 2) | (hi >> 29 & 3), 21)
    return (pc & ~4095) + pages*4096 + (lo >> 10 & 4095)


@cache
def image(target, preset, fork):
    raw, relocs = function_image(target, preset, fork, LEAF)
    code = bytearray(raw)
    for off, label, kind in relocs:
        ac.require(target == "linux-riscv64" and label.startswith(".local+"), "nonlocal relocation")
        to = int(label.split("+")[1], 0)
        ac.require(to % 4 == 0 and 0 <= to < len(raw), "invalid transfer")
        if kind == "R_RISCV_BRANCH":
            patch_local(code, off, kind, to)
        else:
            ac.require(kind == "R_RISCV_JAL" and code[off:off+4].hex() == "6f000000", "expected JAL x0")
            d = (to-off) & 0x1fffff
            word = 0x6f | ((d >> 20) << 31) | ((d >> 1) & 1023) << 21 | ((d >> 11) & 1) << 20 | (d & 0xff000)
            code[off:off+4] = word.to_bytes(4, "little")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return bytes(code)


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    os_name, isa = target.split("-")
    reports = []
    for path, preset, accelerated in profiles(directory, target):
        app = path.name.startswith("lantern-")
        if not app and not all_binaries:
            continue
        raw = path.read_bytes()
        mappings = tuple(executable_mappings(raw, os_name, isa))
        read = mapped_reader(raw, mappings, path)
        constants = mapped_reader(raw, tuple(readonly_mappings(raw, os_name)), path)
        syms = symbol_addresses(path, nm)

        def named(name):
            choices = syms.get(name, ())
            ac.require(len(choices) == 1, f"{path}: expected one {name}")
            return next(iter(choices))

        entries = []
        for prefix in (("", "lx_") if app and isa != "riscv64" else (("lx_" if accelerated else ""),)):
            profile = "lx" if prefix else "scalar"
            blob = bytearray()
            for fork in ac.FORKS:
                stem = (prefix if app else "") + "lantern_" + fork + "_"
                body = image(target, preset, fork)
                table = descriptors(preset, fork == "gloas")
                calls, leaves, tables = [], set(), set()
                for name, pattern in zip(("state_cache_size", "state_cache_init"), CALLERS[isa]):
                    start = pc = named(stem + name)
                    for token in pattern.split():
                        if token == "T":
                            addr = address(isa, read, pc)
                            ac.require(addr % 8 == 0 and constants(addr, len(table)) == table,
                                       f"{path}: wrong table at {addr:#x} for {stem}{name}")
                            tables.add(addr)
                            pc += 7 if isa == "x86_64" else 8
                        elif token == "C":
                            dest, disp, operand = signed_call(isa, read, pc, int(isa == "x86_64"))
                            ac.require(isa != "riscv64" or (pc+disp) % 4 == 0, "misaligned JALR")
                            leaves.add(dest)
                            calls.append(dict(caller=stem+name, entry=start, site=pc, destination=dest,
                                              resume=pc+slot.CALL_BYTES[isa], displacement=disp,
                                              operand=operand.hex()))
                            pc += slot.CALL_BYTES[isa]
                        else:
                            want = bytes.fromhex(token)
                            ac.require(read(pc, len(want)) == want, f"{path}: {stem}{name} at {pc-start}")
                            pc += len(want)
                ac.require(len(leaves) == len(tables) == 1 and len(calls) == 3, "inconsistent layout sites")
                leaf, addr = leaves.pop(), tables.pop()
                ac.require(read(leaf, len(body)) == body, f"{path}: {stem}sr_layout bytes")
                ac.require(isa == "x86_64" or leaf % 4 == 0, "code alignment")
                ac.require(isa != "x86_64" or 0 < leaf < 2**47-len(body), "noncanonical PC")
                bias = 0x80000000 if isa == "riscv64" and leaf < 0x80000000 else 0
                if isa == "riscv64":
                    for pos, size in ((leaf, len(body)), (addr, len(table))):
                        ac.require(0x80000000 <= pos+bias <= 0x100000000-size, "Sail RAM")
                entries.append(dict(name=LEAF, fork=fork, profile=profile, address=leaf, bias=bias,
                                    table=addr, table_sha256=hashlib.sha256(table).hexdigest(),
                                    calls=calls, body_sha256=hashlib.sha256(body).hexdigest()))
                if bodies and app:
                    if not blob:
                        blob += struct.pack("<Q", len(body)) + body
                    ac.require(blob[8:8+len(body)] == body, "fork changed layout code")
                    if fork in ("phase0", "gloas"):
                        blob += table
            if bodies and app:
                (directory / f"sr-layout-{preset}-{profile}.bin").write_bytes(blob)
        for name in (LEAF,):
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
