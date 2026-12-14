#!/usr/bin/env python3
"""Check each linked committee cache size body and each app sizing call site."""

import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_sha256_short_linked import executable_text, symbol_addresses

FN = "lantern_committee_cache_size"
APP = "lantern_app_state_cache"
APP_MAIN = "lantern_app_main"


def signed(value, width):
    high = 1 << (width - 1)
    return (value ^ high) - high


def riscv_b_displacement(word):
    value = ((word >> 31) << 12) | ((word >> 7 & 1) << 11)
    value |= ((word >> 25 & 0x3F) << 5) | ((word >> 8 & 0xF) << 1)
    return signed(value, 13)


def patch_local(body, relocs, isa):
    if not relocs:
        return body
    ac.require(isa == "riscv64" and len(relocs) == 1, "unexpected sizing relocation")
    offset, target, kind = relocs[0]
    ac.require(kind == "R_RISCV_BRANCH" and target.startswith(".local+0x"),
               "sizing relocation must stay inside the body")
    destination = int(target.removeprefix(".local+"), 16)
    distance = destination - offset
    ac.require(0 <= destination < len(body) and distance % 2 == 0 and -4096 <= distance < 4096,
               "invalid sizing branch offset")
    word, = struct.unpack_from("<I", body, offset)
    ac.require(word & 0x707F == 0x6063, "expected sizing BLTU")
    imm = distance & 0x1FFF
    word |= ((imm >> 12) << 31) | ((imm >> 5 & 0x3F) << 25)
    word |= ((imm >> 1 & 0xF) << 8) | ((imm >> 11 & 1) << 7)
    ac.require(riscv_b_displacement(word) == distance, "sizing branch does not reach overflow exit")
    return body[:offset] + struct.pack("<I", word) + body[offset + 4:]


def call_target(read, isa, site, kind):
    if isa == "x86_64":
        ac.require(kind == "rel32" and read(site - 1, 1) == b"\xe8", "expected CALL rel32")
        displacement, = struct.unpack("<i", read(site, 4))
        return site - 1, site + 4, site + 4 + displacement
    if isa == "arm64":
        word, = struct.unpack("<I", read(site, 4))
        ac.require(kind == "call" and word >> 26 == 0x25, "expected BL")
        return site, site + 4, site + signed(word & 0x3FFFFFF, 26) * 4
    upper, lower = struct.unpack("<II", read(site, 8))
    ac.require(kind in ("R_RISCV_CALL", "R_RISCV_CALL_PLT") and upper & 0xFFF == 0x097
               and lower & 0xFFFFF == 0x080E7, "expected AUIPC/JALR with ra")
    return site, site + 8, (site + signed(upper & 0xFFFFF000, 32) + signed(lower >> 20, 12)) & ~1


def resume_target(read, isa, site):
    """Check the unconditional fork-dispatch edge to the common status guard."""
    if isa == "x86_64":
        opcode = read(site, 1)
        if opcode == b"\xeb":
            return site + 2 + signed(read(site + 1, 1)[0], 8)
        ac.require(opcode == b"\xe9", "expected JMP from fork resume")
        return site + 5 + struct.unpack("<i", read(site + 1, 4))[0]
    if isa == "arm64":
        word, = struct.unpack("<I", read(site, 4))
        ac.require(word >> 26 == 5, "expected B from fork resume")
        return site + 4 * signed(word & 0x3FFFFFF, 26)
    half, = struct.unpack("<H", read(site, 2))
    ac.require(half & 0xE003 == 0xA001, "expected C.J from fork resume")
    imm = (half >> 12 & 1) << 11 | (half >> 11 & 1) << 4 | (half >> 9 & 3) << 8
    imm |= (half >> 8 & 1) << 10 | (half >> 7 & 1) << 6 | (half >> 6 & 1) << 7
    imm |= (half >> 3 & 7) << 1 | (half >> 2 & 1) << 5
    return site + signed(imm, 12)


def overflow_guard(read, isa, site):
    if isa == "x86_64":
        ac.require(read(site, 3) == b"\x48\x85\xc0", "missing app status TEST")
        if read(site + 3, 1) == b"\x75":
            destination = site + 5 + signed(read(site + 4, 1)[0], 8)
        else:
            ac.require(read(site + 3, 2) == b"\x0f\x85", "missing app status JNZ")
            destination = site + 9 + struct.unpack("<i", read(site + 5, 4))[0]
        ac.require(read(destination, 3) == bytes.fromhex("4889e7"), "overflow route must start preparation for the next optional cache")
    elif isa == "arm64":
        word, = struct.unpack("<I", read(site, 4))
        ac.require(word & 0xFF00001F == 0xB5000000, "missing app status CBNZ")
        destination = site + 4 * signed(word >> 5 & 0x7FFFF, 19)
        ac.require(read(destination, 4) == bytes.fromhex("e0430091"), "overflow route must start preparation for the next optional cache")
    else:
        half, = struct.unpack("<H", read(site, 2))
        if half & 0xE383 == 0xE101:
            imm = (half >> 12 & 1) << 8 | (half >> 10 & 3) << 3 | (half >> 5 & 3) << 6
            imm |= (half >> 3 & 3) << 1 | (half >> 2 & 1) << 5
            destination = site + signed(imm, 9)
        else:
            word, = struct.unpack("<I", read(site, 4))
            ac.require(word & 0x01FFF07F == 0x00051063, "missing app status BNEZ")
            destination = site + riscv_b_displacement(word)
        ac.require(read(destination, 2) == bytes.fromhex("0a85"), "overflow route must start preparation for the next optional cache")
    ac.require(site < destination, "overflow branch must skip allocation and initialization")
    return destination


def app_calls(build, target, preset):
    os_name, isa = target.split("-", 1)
    app = ac.object_path(build, os_name, isa, preset, "app")
    if app.is_file():
        data = app.read_bytes()
    else:
        archive = build / target / f"liblantern-{preset}.a"
        data = subprocess.run(["ar", "-p", archive, "app.o"], check=True, capture_output=True).stdout
    obj = ac.parse_object(data, os_name, isa)
    info = ac.normalize_slice(obj, APP)
    delta = obj.functions[APP].offset - obj.functions[APP_MAIN].offset
    sites = [(offset, name, kind) for offset, name, kind in info.relocations
             if name.endswith("_committee_cache_size")]
    return sites, delta


def check(path, target, preset, build, nm, output_bodies=None):
    os_name, isa = target.split("-", 1)
    text_base, text = executable_text(path, os_name, isa)
    symbols = symbol_addresses(path, nm)
    _, _, images, relocs, variants = ac.parse_lean_image(ac.lean_image_path(ac.ROOT, isa, FN), isa)

    def read(address, length):
        return ac.chunk(text, address - text_base, length)

    def only_address(symbol):
        values = symbols.get(symbol, ())
        ac.require(len(values) == 1, f"{path}: expected one {symbol} entry")
        return next(iter(values))

    sites, app_delta = app_calls(build, target, preset)
    ac.require([name for _, name, _ in sites] ==
               [f"lantern_{fork}_committee_cache_size" for fork in ac.FORKS], "unexpected app fork order")
    prefixes = ("",) if isa == "riscv64" else ("", "lx_")
    # Both application copies share a local symbol on ELF and Mach-O. Identify
    # the copy by its actual Phase0 transfer and check every arm of its dispatch.
    app_bases = symbols.get(APP, set()) | symbols.get(f"lx_{APP}", set())
    if os_name == "macos":
        # Apple ld strips this temporary local symbol. The app object's main
        # entry and helper are in one unchanged text span. Check the resulting
        # caller placement against every actual fork transfer below.
        app_bases = {only_address(pre + APP_MAIN) + app_delta for pre in prefixes}
    ac.require(len(app_bases) == len(prefixes), f"{path}: expected application copies")
    seen = set()
    bindings = []
    for pre in prefixes:
        phase0 = only_address(pre + sites[0][1])
        offset, _, kind = sites[0]
        matching = [base for base in app_bases if call_target(read, isa, base + offset, kind)[2] == phase0]
        ac.require(len(matching) == 1, f"{path}: ambiguous {pre or 'scalar'} application copy")
        base = matching[0]
        _, guard, _ = call_target(read, isa, base + sites[-1][0], sites[-1][2])
        fallback = overflow_guard(read, isa, guard)
        for fork, (offset, name, kind) in zip(ac.FORKS, sites):
            entry = only_address(pre + name)
            site, resume, destination = call_target(read, isa, base + offset, kind)
            ac.require(destination == entry, f"{path}: incorrect {pre}{fork} sizing call target")
            ac.require(resume == guard or resume_target(read, isa, resume) == guard,
                       f"{path}: {pre}{fork} sizing return misses the status guard")
            indices = [i for os, p, f, i in variants if os in (None, os_name) and p == preset and f == fork]
            ac.require(len(indices) == 1, f"{target}/{preset}/{fork}: missing or ambiguous proof image")
            idx = indices[0]
            expected = patch_local(images[idx], relocs[idx], isa)
            actual = read(entry, len(expected))
            ac.require(actual == expected, f"{path}: {pre}{name} differs from its modeled bytes")
            ac.require(entry not in seen and (isa == "x86_64" or entry % 4 == 0),
                       f"{path}: overlapping or improperly aligned entries")
            seen.add(entry)
            # Sail can fetch four bytes at the final compressed return.
            if isa == "riscv64" and len(actual) % 4 == 2:
                actual = read(entry, len(actual) + 2)
            label = f"{target}-{preset}-{pre}{fork}"
            if output_bodies:
                (output_bodies / f"{label}.bin").write_bytes(actual)
            bindings.append(dict(fork=fork, profile="lx" if pre else "scalar", body=label,
                                 call=hex(site), resume=hex(resume), entry=hex(entry), body_bytes=len(expected), size=len(actual),
                                 offset=entry - resume if isa == "x86_64" else entry - site,
                                 status_guard=hex(guard), optional_cache_fallback=hex(fallback),
                                 sha256=hashlib.sha256(actual).hexdigest()))
    local = symbols.get(FN, set())
    ac.require(not local or local == seen, f"{path}: local sizing symbols disagree with reachable copies")
    return dict(binary=str(path), target=target, preset=preset,
                binary_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                executable_text_vaddr=hex(text_base), bindings=bindings)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=[f"{os}-{isa}" for isa, oses in ac.OSES.items() for os in oses])
    parser.add_argument("--build", type=Path, default=ac.ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--bodies", type=Path)
    args = parser.parse_args()
    if args.bodies:
        args.bodies.mkdir(parents=True, exist_ok=True)
    for preset in ac.PRESETS:
        suffix = ".exe" if args.target.startswith("windows-") else ""
        path = args.build / args.target / f"lantern-{preset}{suffix}"
        print(json.dumps(check(path, args.target, preset, args.build, args.nm, args.bodies)))


if __name__ == "__main__":
    main()
