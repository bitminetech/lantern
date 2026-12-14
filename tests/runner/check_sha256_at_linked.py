#!/usr/bin/env python3
"""Check the exact linked Gloas SHA-at wrapper and both caller sites."""

import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
import proof_registration as registration
from check_pubkey_cache_size_linked import call_target, riscv_b_displacement, signed
from check_sha256_short_linked import executable_text, model_callee, symbol_addresses

FN = "lantern_sha256_at"
CALLER = "lantern_compute_execution_block_hash"
ANCHOR = "lantern_gloas_get_execution_requests_list"
SHA = "crypto_sha256"
TARGETS = tuple(f"{os}-{isa}" for isa, oses in ac.OSES.items() for os in oses)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def object_calls(obj, fn, target):
    """Reconcile resolved object calls and explicit references to the local helper."""
    caller = obj.functions[fn]
    destination = obj.functions[target].offset
    body = obj.text[caller.offset:caller.offset + caller.size]
    sites = {(offset, kind) for offset, label, kind in ac.normalize_slice(obj, fn).relocations
             if label == target}
    if obj.isa == "x86_64":
        for i in range(len(body) - 4):
            if body[i] == 0xe8 and caller.offset + i + 5 + struct.unpack_from("<i", body, i + 1)[0] == destination:
                sites.add((i + 1, "rel32"))
    elif obj.isa == "arm64":
        for i in range(0, len(body) - 3, 4):
            word, = struct.unpack_from("<I", body, i)
            if word >> 26 == 0x25 and caller.offset + i + signed(word & 0x3ffffff, 26) * 4 == destination:
                sites.add((i, "call"))
    return sorted(sites)


def check_status_guard(read, isa, resume):
    if isa == "x86_64":
        ac.require(read(resume, 3) == b"\x48\x85\xc0", "expected TEST of the SHA status")
        site = resume + 3
        if read(site, 1) == b"\x75":
            return site + 2 + signed(read(site + 1, 1)[0], 8)
        ac.require(read(site, 2) == b"\x0f\x85", "expected JNZ after SHA status")
        return site + 6 + struct.unpack("<i", read(site + 2, 4))[0]
    if isa == "arm64":
        word, = struct.unpack("<I", read(resume, 4))
        ac.require(word & 0xff00001f == 0xb5000000, "expected CBNZ of the SHA status")
        return resume + signed(word >> 5 & 0x7ffff, 19) * 4
    half, = struct.unpack("<H", read(resume, 2))
    if half & 0xe383 == 0xe101:
        imm = (half >> 12 & 1) << 8 | (half >> 10 & 3) << 3 | (half >> 5 & 3) << 6
        imm |= (half >> 3 & 3) << 1 | (half >> 2 & 1) << 5
        return resume + signed(imm, 9)
    word, = struct.unpack("<I", read(resume, 4))
    ac.require(word & 0x01fff07f == 0x00051063, "expected BNEZ of the SHA status")
    return resume + riscv_b_displacement(word)


def patch_local(body, at, kind, target):
    delta = target - at
    ac.require(delta % 2 == 0 and 0 <= target < len(body), "bad RISC-V local branch")
    if kind == "R_RISCV_BRANCH":
        word, = struct.unpack_from("<I", body, at)
        ac.require(word & 0xfe000f80 == 0 and -4096 <= delta < 4096, "bad B immediate field")
        imm = delta & 0x1fff
        word |= ((imm >> 12) << 31) | ((imm >> 5 & 63) << 25) | ((imm >> 1 & 15) << 8) | ((imm >> 11 & 1) << 7)
        struct.pack_into("<I", body, at, word)
    elif kind == "R_RISCV_RVC_BRANCH":
        half, = struct.unpack_from("<H", body, at)
        ac.require(half & 0x1c7c == 0 and -256 <= delta < 256, "bad CB immediate field")
        imm = delta & 0x1ff
        half |= (imm >> 8 & 1) << 12 | (imm >> 3 & 3) << 10 | (imm >> 6 & 3) << 5
        half |= (imm >> 1 & 3) << 3 | (imm >> 5 & 1) << 2
        struct.pack_into("<H", body, at, half)
    else:
        ac.require(kind == "R_RISCV_RVC_JUMP", f"unsupported relocation {kind}")
        half, = struct.unpack_from("<H", body, at)
        ac.require(half & 0x1ffc == 0 and -2048 <= delta < 2048, "bad CJ immediate field")
        imm = delta & 0xfff
        half |= (imm >> 11 & 1) << 12 | (imm >> 4 & 1) << 11 | (imm >> 8 & 3) << 9
        half |= (imm >> 10 & 1) << 8 | (imm >> 6 & 1) << 7 | (imm >> 7 & 1) << 6
        half |= (imm >> 1 & 7) << 3 | (imm >> 5 & 1) << 2
        struct.pack_into("<H", body, at, half)


def linked_image(body, relocs, isa, entry, sha):
    expected = bytearray(body)
    for at, symbol, kind in relocs:
        if symbol.startswith(".local+"):
            ac.require(isa == "riscv64", f"unexpected local relocation on {isa}")
            patch_local(expected, at, kind, int(symbol.removeprefix(".local+"), 16))
        else:
            ac.require(symbol == SHA, f"unexpected SHA-at callee {symbol}")
            site = entry + at
            if isa == "x86_64":
                struct.pack_into("<i", expected, at, sha - site - 4)
            elif isa == "arm64":
                delta = sha - site
                ac.require(delta % 4 == 0 and -2**27 <= delta < 2**27, "unreachable SHA BL")
                struct.pack_into("<I", expected, at, 0x94000000 | (delta // 4 & 0x3ffffff))
            else:
                delta = sha - site
                hi = (delta + 2048) // 4096
                lo = delta - 4096 * hi
                ac.require(-2**19 <= hi < 2**19 and sha % 2 == 0, "unreachable SHA AUIPC/JALR")
                struct.pack_into("<II", expected, at, (hi & 0xfffff) << 12 | 0x97, (lo & 0xfff) << 20 | 0x80e7)
    return bytes(expected)


@cache
def expected_sha(build, target, os, isa, accelerated):
    if (build / "deps/asm-crypto/.git").exists() or accelerated:
        return model_callee(ac.ROOT, build, target, os, isa, accelerated)
    ac.require(os == "macos", "scalar model checkout is missing")
    entry = registration.external_callees(registration.load(ac.ROOT), isa)[SHA]
    obj = (build / target / entry["object_relpath"]).read_bytes()
    ac.require(digest(obj) == entry["object_sha256"][target], "unexpected SHA object hash")
    parsed = ac.parse_object(obj, os, isa)
    ac.require(parsed.text_labels.get("_" + SHA, parsed.text_labels.get(SHA)) == 0,
               "unexpected scalar SHA object entry")
    return parsed.text


@cache
def model_wrapper(isa, os, preset):
    _, _, bodies, relocs, variants = ac.parse_lean_image(ac.lean_image_path(ac.ROOT, isa, FN), isa)
    indices = {index for variant_os, variant_preset, fork, index in variants
               if variant_os in (None, os) and variant_preset == preset and fork == "gloas"}
    ac.require(len(indices) == 1, "expected one wrapper image for the target / preset")
    i, = indices
    return bodies[i], relocs[i]


@cache
def object_contract(build, target, preset, lx):
    os, isa = target.split("-", 1)
    prefix = "lx_" if lx else ""
    directory = build / target / preset
    if lx:
        directory /= "lx"
    path = directory / "gloas.o"
    if path.is_file():
        data = path.read_bytes()
    else:
        archive = build / target / f"liblantern-{preset}{'-lx' if lx else ''}.a"
        data = subprocess.run(["ar", "-p", archive, "gloas.o"], check=True, capture_output=True).stdout
    obj = ac.parse_object(data, os, isa)
    anchor_offset = obj.text_labels[prefix + ANCHOR]
    wrapper = obj.functions[FN]
    caller = obj.functions[CALLER]
    sites = object_calls(obj, CALLER, FN)
    ac.require(len(sites) == 2, f"{path}: expected two SHA-at caller sites, found {sites}")
    return wrapper.offset - anchor_offset, caller.offset - anchor_offset, caller.size, sites


def check(path, build, target, preset, accelerated, native, nm):
    os, isa = target.split("-", 1)
    body, relocs = model_wrapper(isa, os, preset)
    sha_relocs = [(at, kind) for at, name, kind in relocs if name == SHA]
    ac.require(len(sha_relocs) == 1, f"{path}: expected one outgoing SHA call")
    text_base, text = executable_text(path, os, isa)
    symbols = symbol_addresses(path, nm)

    def read(address, length):
        return ac.chunk(text, address - text_base, length)

    def entry(name):
        values = symbols.get(name, ())
        ac.require(len(values) == 1, f"{path}: expected one {name} text entry")
        return next(iter(values))

    bindings = []
    prefixes = ("", "lx_") if native and isa != "riscv64" else ("",)
    for prefix in prefixes:
        anchor = entry(prefix + ANCHOR)
        sha = entry(prefix + SHA)
        wrapper_delta, caller_delta, caller_size, caller_sites = object_contract(build, target, preset, bool(prefix))
        if isa == "riscv64":
            # R_RISCV_ALIGN changes distances between functions at link time.
            wrapper_entry = entry(FN)
            caller_entry = entry(CALLER)
        else:
            wrapper_entry = anchor + wrapper_delta
            caller_entry = anchor + caller_delta
        body_actual = read(wrapper_entry, len(body))
        expected = linked_image(body, relocs, isa, wrapper_entry, sha)
        ac.require(body_actual == expected, f"{path}: wrapper differs at {wrapper_entry:#x}")
        at, kind = sha_relocs[0]
        sha_site, sha_resume, sha_target = call_target(read, isa, wrapper_entry + at, kind)
        ac.require(sha_target == sha, f"{path}: outgoing call targets {sha_target:#x}, expected {sha:#x}")
        profile = accelerated or bool(prefix)
        callee = expected_sha(build, target, os, isa, profile)
        ac.require(read(sha, len(callee)) == callee, f"{path}: actual linked SHA callee differs at {sha:#x}")
        sites = []
        for offset, kind in caller_sites:
            site, resume, destination = call_target(read, isa, caller_entry + offset, kind)
            ac.require(destination == wrapper_entry, f"{path}: wrong SHA-at call target at {site:#x}")
            guard = check_status_guard(read, isa, resume)
            ac.require(caller_entry <= guard < caller_entry + caller_size,
                       f"{path}: caller failure branch leaves its function")
            sites.append(dict(call=hex(site), status=hex(resume), nonzero=hex(guard)))
        ac.require(sites[0]["nonzero"] == sites[1]["nonzero"], f"{path}: inconsistent caller status exits")
        bindings.append(dict(
            profile="accelerated" if profile else "scalar", namespace=prefix,
            wrapper=hex(wrapper_entry), wrapper_bytes=body_actual.hex(), caller=hex(caller_entry),
            sha=hex(sha), sha_bytes_sha256=digest(callee), sha_size=len(callee),
            sha_call=hex(sha_site), sha_call_bytes=read(sha_site, sha_resume - sha_site).hex(),
            sha_delta=sha - wrapper_entry, caller_sites=sites,
        ))
    labeled = symbols.get(FN, set())
    ac.require(not labeled or labeled == {int(b["wrapper"], 16) for b in bindings},
               f"{path}: local wrappers and linked Gloas anchors disagree")
    return dict(binary=str(path), target=target, preset=preset, binary_sha256=digest(path.read_bytes()),
                executable_text_vaddr=hex(text_base), executable_text_size=len(text), bindings=bindings)


MODULES = {
    "x86_64": "X86_64",
    "arm64": "ARM64",
    "riscv64": "RISCV64",
}


def write_certificates(path, isa, records):
    namespace = f"Lantern.Proofs.{MODULES[isa]}.lantern_sha256_at.Linked"
    rows = sorted({(b["sha_delta"], bytes.fromhex(b["wrapper_bytes"]),
                    bytes.fromhex(b["sha_call_bytes"]))
                   for record in records for b in record["bindings"]})
    with path.open("w") as out:
        print(f"import LanternProofs.{MODULES[isa]}.lantern_sha256_at.Linked", file=out)
        print(f"open {namespace}", file=out)
        for index, (delta, body, instruction) in enumerate(rows):
            body_bytes = ", ".join(f"0x{byte:02x}" for byte in body)
            if isa == "x86_64":
                immediate, = struct.unpack_from("<i", instruction, 1)
                disp = immediate % 2**64
                print(f"""theorem x86Linked{index} :
    relocatedBytes 0x{disp:x}#64 = ByteArray.mk #[{body_bytes}] ∧
    dispFromBytes (relocatedBytes 0x{disp:x}#64) = 0x{disp:x}#64 ∧
    58#64 + 0x{disp:x}#64 = 0x{delta % 2**64:x}#64 := by decide
#print axioms x86Linked{index}""", file=out)
            elif isa == "arm64":
                words = struct.unpack(f"<{len(body) // 4}I", body)
                encoded_words = ", ".join(f"0x{word:08x}#32" for word in words)
                word, = struct.unpack("<I", instruction)
                disp = (delta - 56) % 2**64
                print(f"""theorem armLinked{index} :
    relocatedWords 0x{disp:x}#64 = #[{encoded_words}] ∧
    Arm64.decode 0x{word:08x}#32 = some (.bl 0x{disp:x}#64) ∧
    56#64 + displacement 0x{word:08x}#32 = 0x{delta % 2**64:x}#64 := by decide
#print axioms armLinked{index}""", file=out)
            else:
                high, low = struct.unpack("<II", instruction)
                encoded_bytes = ", ".join(f"0x{byte:02x}#8" for byte in body)
                size = delta + 1344
                print(f"""theorem rvLinked{index} :
    relocatedBytes {size} = #[{encoded_bytes}] ∧
    upper {size} = 0x{high:08x}#32 ∧ lower {size} = 0x{low:08x}#32 ∧
    38#64 + displacement 0x{high:08x}#32 0x{low:08x}#32 = 0x{delta % 2**64:x}#64 := by decide +kernel
theorem rvDecodes{index} (s : Lantern.Models.RISCV64.SailMachine)
    (board : Lantern.Proofs.RISCV64.SailData.ScalarBoard s) :
    (LeanRV64D.Functions.ext_decode (upper {size})).run s =
      .ok (Lantern.RISCV64.lantern_sha256_short.i2c (shortSize {size})) s ∧
    (LeanRV64D.Functions.ext_decode (lower {size})).run s =
      .ok (Lantern.RISCV64.lantern_sha256_short.i30 (shortSize {size})) s :=
  linkedCallDecodes {size} s board (by decide) (by decide)
#print axioms rvLinked{index}
#print axioms rvDecodes{index}""", file=out)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--build", type=Path, default=ac.ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--lean-output", type=Path, metavar="PATH")
    args = parser.parse_args()
    directory = args.build / args.target
    extension = ".exe" if args.target.startswith("windows-") else ""
    profiles = ("", "-bls-off")
    if args.target != "linux-riscv64":
        profiles += ("-sha", "-bls-off-sha")
    try:
        records = []
        for preset in ac.PRESETS:
            products = [(f"lantern-{preset}", False, True)]
            products += [(f"runner-{preset}-gloas{suffix}", suffix.endswith("-sha"), False) for suffix in profiles]
            for name, accelerated, native in products:
                result = check(directory / (name + extension), args.build, args.target,
                               preset, accelerated, native, args.nm)
                print(json.dumps(result))
                records.append(result)
        if args.lean_output:
            write_certificates(args.lean_output, args.target.split("-", 1)[1], records)
    except (ac.ArtifactError, KeyError, OSError, struct.error, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
