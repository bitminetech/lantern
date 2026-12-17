#!/usr/bin/env python3
"""Check each list update body and direct call at its linked address."""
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
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses

from check_node_pending_linked import link_local_branches
from functools import cache
import struct

UPDATE = "lantern_set_or_append_list"
FORKS = ac.FORKS


def check_adapter(isa, caller, start, off, fork, name, seq, constants, path, preset):
    state = bytes.fromhex({"x86_64": "4889df", "arm64": "e00313aa", "riscv64": "2685"}[isa])
    k = caller.rfind(state, max(0, off - 100), off)
    ac.require(k >= 0, f"{path}: missing state pointer in {name}")
    at = k + len(state)
    if isa == "x86_64":
        ac.require(caller[at:at+3].hex() == "488d35", f"{path}: expected LEA rsi")
        addr = start + at + 7 + struct.unpack_from("<i", caller, at+3)[0]
        at += 7
    else:
        hi, lo = struct.unpack_from("<II", caller, at)
        if isa == "riscv64":
            ac.require(hi & 0xfff == 0x597 and lo & 0xfffff == 0x58593, f"{path}: expected AUIPC/ADDI a1")
            addr = start + at + sign_extend(hi & 0xfffff000, 32) + sign_extend(lo >> 20, 12)
        elif hi == 0xd503201f and lo & 0x9f00001f == 0x10000001:
            addr = start + at + 4 + sign_extend(((lo >> 5 & 0x7ffff) << 2) | (lo >> 29 & 3), 21)
        else:
            ac.require(hi & 0x9f00001f == 0x90000001 and lo & 0xffc003ff == 0x91000021,
                       f"{path}: expected ADRP/ADD x1")
            pages = sign_extend(((hi >> 5 & 0x7ffff) << 2) | (hi >> 29 & 3), 21)
            addr = ((start + at) & ~4095) + pages * 4096 + ((lo >> 10) & 4095)
        at += 8
    spec = struct.unpack("<QQQ", constants(addr, 24))
    after = off + slot.CALL_BYTES[isa]
    mainnet = preset == "mainnet"
    validators, flags, builders, withdrawals = (
        (524584, 2687304, 2737400, 2742032) if mainnet else (4392, 6984, 10616, 11544))
    last = 0 if fork == "altair" else (2736728 if mainnet else 10328) + 48 * (fork == "gloas")
    if name == "add_validator_to_registry":
        expected = ((validators, validators+16, 128), (validators+16, flags, 8),
                    (flags, flags+16, 1), (flags+16, flags+160, 1), (flags+160, last, 8))[seq]
        index, entry, balance, zero = {
            "x86_64": ("488d9424a0000000", "488d4c2420", "4c89e9", "488d8c24a8000000"),
            "arm64": ("e2830391", "e3830191", "e30316aa", "e3a30391"),
            "riscv64": ("1001", "8a86", "d286", "3401"),
        }[isa]
        setup = index + (entry if seq == 0 else balance if seq == 1 else zero)
        done = seq == (1 if fork == "phase0" else 4)
        resume = {"x86_64": "31c0", "arm64": "000080d2", "riscv64": "0145"}[isa] if done else state.hex()
    elif name == "add_builder_to_registry":
        expected = (builders, withdrawals, 96)
        setup, resume = {"x86_64": ("488d942480000000488d4c2420", "4881c498"),
                         "arm64": ("e2030391e3830191", "fb7345a9"),
                         "riscv64": ("90108a86", "c670e674")}[isa]
    else:
        expected = (withdrawals, withdrawals+16, 40)
        # Read the count from the state and pass separate stack inputs. The
        # payment callers stage all five words, the parent already has a copy.
        idx = ("settle_builder_payment", "process_builder_pending_payments",
               "apply_parent_execution_payload").index(name)
        if isa == "x86_64":
            setup = "488b83" + struct.pack("<I", withdrawals+8).hex() + (
                "4889442420488d542420488d4c2428488b4508488901488b451048894108488b451848894110488b452048894118488b452848894120",
                "4889442430488d542430488d4c2438498b4708488901498b471048894108498b471848894110498b472048894118498b472848894120",
                "4889442428488d542428488d4c2430")[idx]
            resume = "4885c00f85" if idx == 2 else "4885c075"
        elif isa == "arm64":
            setup = ("10e39ad23005a0f2696a70f8" if mainnet else "699256f9") + (
                "e93300f9e2830191e3a30191890640f9690000f9890a40f9690400f9890e40f9690800f9891240f9690c00f9891640f9691000f9",
                "e93b00f9e2c30191e3e30191090740f9690000f9090b40f9690400f9090f40f9690800f9091340f9690c00f9091740f9691000f9",
                "e93700f9e2a30191e3c30191")[idx]
            resume = (("000100b5", "a00200b5", "e00d00b5") if mainnet else
                      ("000100b5", "400200b5", "a00d00b5"))[idx]
        else:
            setup = ("b7d8290093888871a69883b20800" if mainnet else "8d68938808d2a69883b20800") + (
                "16e00a8634008332890023b056008332090123b456008332890123b856008332090223bc56008332890223b05602",
                "16e81008340883328b0023b0560083320b0123b4560083328b0123b8560083320b0223bc560083328b0223b05602",
                "16e430001408")[idx]
            resume = (("01ed", "31e5", "63110518") if mainnet else ("01ed", "29e5", "631f0516"))[idx]
    ac.require(addr % 8 == 0 and spec == expected, f"{path}: {name} invalid PartSpec {spec}")
    ac.require(caller[at:off].hex() == setup, f"{path}: {name} wrong list arguments {seq}")
    ac.require(caller[after:].startswith(bytes.fromhex(resume)), f"{path}: {name} wrong continuation {seq}")
    return dict(address=addr, ref=spec[0], next=spec[1], stride=spec[2])


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    os_name, isa = target.split("-")
    reports = []
    objects = cache(archive_object)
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
            for fork in FORKS:
                stem = (prefix if app else "") + "lantern_" + fork + "_"
                obj = objects(directory, preset, prefix, fork, os_name, isa)
                if fork == "phase0":
                    anchor = "add_validator_to_registry"
                    leaf = named(stem + anchor) - obj.functions["lantern_" + anchor].offset + obj.functions[UPDATE].offset
                    if isa == "riscv64":
                        locals_ = set(syms[UPDATE]) - {named((prefix if app else "") + "lantern_" + f + "_set_or_append_list") for f in FORKS if f != "phase0"}
                        ac.require(len(locals_) == 1, f"{path}: no unique Phase 0 list update")
                        leaf = locals_.pop()
                else:
                    leaf = named(stem + "set_or_append_list")
                expected, relocs = function_image(target, preset, fork, UPDATE)
                ac.require(isa == "riscv64" or not relocs, f"{path}: unexpected relocation")
                body = link_local_branches(expected, relocs)
                if isa == "riscv64":
                    ac.check_riscv_instruction_boundaries(body)
                code = read(leaf, len(body))
                ac.require(code[:len(body)] == body, f"{path}: {stem}set_or_append_list bytes")
                ac.require(isa == "x86_64" or leaf % (2 if isa == "riscv64" else 4) == 0, f"{path}: code alignment")
                ac.require(isa != "x86_64" or 0 < leaf < 2**47 - len(code), f"{path}: noncanonical PC")
                bias = 0x80000000 if isa == "riscv64" and leaf < 0x80000000 else 0
                if isa == "riscv64":
                    ac.require(0x80000000 <= leaf+bias <= 0x100000000-len(code), f"{path}: Sail RAM")
                calls = []
                callers = ["add_validator_to_registry"]
                if fork == "gloas":
                    callers += ["settle_builder_payment", "add_builder_to_registry",
                                "process_builder_pending_payments", "apply_parent_execution_payload"]
                for name in callers:
                    fn = obj.functions["lantern_" + name]
                    start = named(stem + name)
                    ac.require(isa == "riscv64" or start - leaf == fn.offset - obj.functions[UPDATE].offset,
                               f"{path}: caller placement {stem}{name}")
                    caller = read(start, fn.size)
                    sites = slot.decoded_calls(isa, caller, start, leaf)
                    count = (2 if fork == "phase0" else 5) if name == callers[0] else 1
                    ac.require(len(sites) == count, f"{path}: {stem}{name} calls at {sites}")
                    for seq, off in enumerate(sites):
                        descriptor = check_adapter(isa, caller, start, off, fork, name, seq, constants, path, preset)
                        site = start + off
                        dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                        ac.require(dest == leaf and (isa != "riscv64" or (site+disp) % 2 == 0),
                                   f"{path}: wrong list update target")
                        calls.append(dict(caller=stem + name, entry=start, site=site, target=dest,
                                          resume=site+slot.CALL_BYTES[isa], displacement=disp,
                                          operand=operand.hex(), descriptor=descriptor,
                                          caller_sha256=hashlib.sha256(caller).hexdigest()))
                entries.append(dict(name=UPDATE, fork=fork, profile=profile, address=leaf, bias=bias,
                                    calls=calls, code_bytes=len(body), fetch_bytes=len(code),
                                    body_sha256=hashlib.sha256(code).hexdigest()))
                if bodies and app:
                    blob += struct.pack("<Q", len(code)) + code
            if bodies and app:
                (directory / f"set-or-append-list-{preset}-{profile}.bin").write_bytes(blob)
        if UPDATE in syms:
            ac.require({x["address"] for x in entries} == syms[UPDATE], f"{path}: unbound {UPDATE}")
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
