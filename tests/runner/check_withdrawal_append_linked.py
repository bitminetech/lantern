#!/usr/bin/env python3
"""Bind withdrawal append helpers, pointer setup and overflow returns."""
import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
import check_node_store_slot_linked as slot
from check_get_seed_linked import function_image, profiles, signed_call
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses


VALIDATOR = "lantern_append_withdrawal"
ADDRESS = "lantern_append_address_withdrawal"
FORKS = ("capella", "deneb", "electra", "fulu", "gloas")


def callers(fork, name):
    if name == ADDRESS:
        return {}
    result = {}
    if fork in FORKS[2:]:
        result["get_pending_partial_withdrawals"] = 32
    return result


@cache
def image(target, preset, fork, name):
    code, relocs = function_image(target, preset, fork, name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    ac.require(len(code) == 232 and relocs == [(8, ".local+0xe4", "R_RISCV_BRANCH")],
               f"{name}: unexpected branch layout")
    body = bytearray(code)
    word, = struct.unpack_from("<I", code, 8)
    ac.require(word == 0x30063, f"{name}: expected unrelocated beq t1,zero")
    delta = 228 - 8
    struct.pack_into("<I", body, 8, word | ((delta >> 5) << 25) | (((delta >> 1) & 15) << 8))
    ac.check_riscv_instruction_boundaries(body)
    return bytes(body)


def arguments(isa, key):
    # Spill the three u64 inputs, then pass their addresses in argument slots 1, 2 and 4.
    offset = {"arm64": 96, "x86_64": 32, "riscv64": 0}[isa] + key
    if isa == "x86_64":
        return b"".join(bytes([rex, opcode, mod, 0x24, offset + i * 8])
                        for opcode in (0x89, 0x8d)
                        for i, (rex, mod) in enumerate(((0x48, 0x74), (0x48, 0x54), (0x4c, 0x44))))
    if isa == "arm64":
        return b"".join(struct.pack("<I", op | ((offset + 8 * i) << shift) | reg)
                        for op, shift in ((0xf90003e0, 7), (0x910003e0, 10))
                        for i, reg in enumerate((1, 2, 4)))
    return struct.pack("<6H", *{
        16: (0xe82e, 0xec32, 0xf03a, 0x080c, 0x0830, 0x1018),
        32: (0xf02e, 0xf432, 0xf83a, 0x100c, 0x1030, 0x1818),
        48: (0xf82e, 0xfc32, 0xe0ba, 0x180c, 0x1830, 0x0098),
    }[key])


def error_exit(isa, text, off, key):
    # Each nonzero result must branch to the first instruction of LEAVE.
    if isa == "x86_64":
        ac.require(text[off:off+4] == bytes.fromhex("4885c075"), "missing test rax,rax / jne")
        dest = off + 5 + struct.unpack_from("<b", text, off+4)[0]
        head = bytes([0x48, 0x83, 0xc4, key + 72])
    elif isa == "arm64":
        word, = struct.unpack_from("<I", text, off)
        ac.require(word & 0xff00001f == 0xb5000000, "missing cbnz x0")
        dest = off + ((word >> 5) & 0x7ffff) * 4
        head = struct.pack("<I", 0xa94573fb)
    else:
        word, = struct.unpack_from("<H", text, off)
        ac.require(word & 0xf383 == 0xe101, "missing forward c.bnez a0")
        dest = off + ((word >> 2 & 1) << 5) + ((word >> 3 & 3) << 1)
        dest += ((word >> 5 & 3) << 6) + ((word >> 10 & 3) << 3)
        head = struct.pack("<H", {16: 0x70c2, 32: 0x6086, 48: 0x60c6}[key])
    ac.require(off < dest < len(text) and text[dest:dest+len(head)] == head,
               f"{isa}: wrong failure exit at {dest:#x}, got {text[dest:dest+4].hex()}")
    return dest


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False, name=VALIDATOR):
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
            forks = FORKS if name == VALIDATOR else ("gloas",)
            anchors = {f: named(prefix + f"lantern_{f}_get_validators_sweep_withdrawals") for f in forks}
            for member in forks:
                obj = get_object(directory, preset, "", member, os_name, isa)
                anchor = f"lantern_{member}_get_validators_sweep_withdrawals"
                if isa == "riscv64":
                    values = sorted(syms[name])
                    ac.require(len(values) == len(forks), f"{path}: {name} multiplicity")
                    leaf = values[sorted(anchors.values()).index(anchors[member])]
                else:
                    leaf = anchors[member] + obj.functions[name].offset - obj.functions[anchor].offset
                start = anchors[member]
                text = read(start, obj.functions[anchor].size)
                ac.require(not slot.decoded_calls(isa, text, start, leaf),
                           f"{path}: unexpected {anchor} transfer to {name}")
                # Inlined builder paths must have no remaining transfers to this helper.
                if name == ADDRESS:
                    for operation in ("get_builder_withdrawals", "get_builders_sweep_withdrawals"):
                        caller = "lantern_gloas_" + operation
                        start = named(prefix + caller)
                        text = read(start, obj.functions[caller].size)
                        ac.require(not slot.decoded_calls(isa, text, start, leaf),
                                   f"{path}: unexpected {caller} transfer to {name}")
                sites = []
                for operation, key in callers(member, name).items():
                    caller = f"lantern_{member}_{operation}"
                    start = named(prefix + caller)
                    text = read(start, obj.functions[caller].size)
                    positions = slot.decoded_calls(isa, text, start, leaf)
                    ac.require(len(positions) == 1, f"{path}: wrong {caller} sites {positions}")
                    for off in positions:
                        before = arguments(isa, key)
                        site = start + off
                        resume = site + slot.CALL_BYTES[isa]
                        dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                        ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                                   f"{path}: wrong transfer to {name}")
                        ac.require(off >= len(before) and text[off-len(before):off] == before, f"{path}: wrong {caller} setup")
                        sites.append(dict(caller=caller, entry=start, site=site, resume=resume,
                                          displacement=disp, operand=operand.hex(), input_offset=key,
                                          failure=start + error_exit(isa, text, resume - start, key)))
                body = image(target, preset, member, name)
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
    parser.add_argument("--function", choices=(VALIDATOR, ADDRESS), required=True)
    args = parser.parse_args()
    for report in check_target(args.directory, args.target, args.nm, args.write_bodies, args.all_binaries, args.function):
        print(json.dumps(report, sort_keys=True))
