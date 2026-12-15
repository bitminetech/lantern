#!/usr/bin/env python3
"""Bind block scratch space and both checked caller queries."""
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


FORKS = ("phase0", "altair", "bellatrix", "capella", "deneb", "electra", "fulu", "gloas")
CALLERS = {"lantern_block_scratch": ("lantern_process_block", "lantern_state_transition")}


@cache
def image(target, preset, member, name):
    code, relocs = function_image(target, preset, member, name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


def wrapper(isa, preset, member, text, off):
    # Independently assemble the seven words from the portable block layouts.
    main = preset == "mainnet"
    fixed = 1 << 20
    attest = fixed + 240 + (0x530 if main else 0x170)
    sync = fixed + 24 + (0x7210 if main else 0x910) if member != "phase0" else 0
    wd = fixed + (0x338 + 0x970 if main else 0xf8 + 0x2b0) if member == "gloas" else 0
    keys = fixed + (0x10a8 + 0x6018 if main else 0x128 + 0x318) if member == "gloas" else 0
    tx = member in ("bellatrix", "capella", "deneb", "electra", "fulu")
    body = 0x1c0 if main else 0x188
    end = 0 if member == "bellatrix" else 0x220
    base = fixed + 24 + {"bellatrix": 0x250, "capella": 0x270}.get(member, 0x280)
    if end:
        base += 0x318 if main else 0xd8

    def word(w):
        return struct.pack("<I", w)

    def constant(v, i):
        if isa == "x86_64":
            return b"\xb8" + word(v) + hx("48894424") + bytes([32+8*i])
        if isa == "arm64":
            code = word(0xd2800009 | (v & 65535) << 5)
            if v >> 16:
                code += word(0xf2a00009 | (v >> 16) << 5)
            return code + word(0xf90003e9 | (96+8*i) << 7)
        hi = (v+2048) >> 12
        code = word(hi << 12 | 0x2b7) + word((v & 4095) << 20 | 0x28293) if v else hx("8142")
        return code + struct.pack("<H", 0xe016 | i << 10)

    hx = bytes.fromhex
    code = hx({"x86_64": "4889542420", "arm64": "e23300f9", "riscv64": "32e0"}[isa])
    for i, value in enumerate((attest, sync, wd, keys), 1):
        code += constant(value, i)
    if not tx:
        code += constant(0, 5) + constant(0, 6)
    elif isa == "x86_64":
        code += hx("4c8b86") + word(body) + hx("4901f0")
        code += hx("498b90") + word(end) if end else hx("498b10")
        code += hx("492b9010020000 4889542448") + constant(base, 6) + hx("4801d0 0f82")
        disp = text[off-14:off-10]
        target = off-10 + int.from_bytes(disp, "little", signed=True)
        ac.require(text[target:target+5] == hx("b801000000"), "wrong overflow status")
        code += disp
    elif isa == "arm64":
        code += word(0xf940002c | body << 7) + hx("2c000c8b")
        code += word(0xf940018d | end << 7) + hx("8e0941f9 ad010ecb ed4700f9")
        code += constant(base, 6) + hx("29010dab")
        branch = int.from_bytes(text[off-12:off-8], "little")
        target = off-12 + ((branch >> 5) & 0x7ffff)*4
        ac.require(text[target:target+4] == hx("200080d2"), "wrong overflow status")
        code += word(0x54000002 | (branch & 0xffffe0))
    else:
        code += word(0x5be03 | body << 20) + hx("2e9e")
        code += word(0xe3e83 | end << 20) + hx("033f0e21 b38eee41 76f4")
        code += constant(base, 6) + hx("f692")
        branch = int.from_bytes(text[off-8:off-4], "little")
        target = off-8 + ((branch >> 7) & 30) + ((branch >> 20) & 0x7e0) + ((branch & 128) << 4)
        ac.require(text[target:target+2] == hx("0545"), "wrong overflow status")
        code += word(0x1d2e063 | (branch & 0x7e000f80))
    if isa == "x86_64":
        return code + hx("488d7c2420 488d742458"), hx("488b442458")
    if isa == "arm64":
        return code + hx("e0830191 e1630291"), hx("e04f40f9")
    return code + hx("0a852c18"), hx("6275")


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
                        if symbol != "lantern_block_scratch":
                            return named(f"lantern_{member}_" + symbol.removeprefix("lantern_"))
                        end = named(f"lantern_{member}_process_block")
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
                            before, after = wrapper(isa, preset, member, text, off)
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
                        stem = "block-scratch"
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
