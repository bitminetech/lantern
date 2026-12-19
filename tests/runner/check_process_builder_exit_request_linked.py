#!/usr/bin/env python3
"""Bind the builder exit leaf and the apply_parent_execution_payload call per fork."""
import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
import check_node_store_slot_linked as slot
from check_get_seed_linked import function_image, profiles, signed_call
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses

from check_sha256_at_linked import patch_local

COUNT = "lantern_process_builder_exit_request"
FORKS = ("gloas",)

# Restore scratch capacity and pass state, request, config, scratch, result.
SETUP = {
    "x86_64": "4d897d004889df488b34244c89e24c89e94d89f0",
    "arm64": "d80200f9e00313aae10319aae20315aae30316aae40317aa",
    "riscv64": "23306a012685de854e86d2865687",
}


def resume_checks(isa, read, resume, end):
    """Decode both error branches, including the intervening result load."""
    length = 11 if isa == "x86_64" else 12
    ac.require(resume + length <= end, "truncated status check")
    b = read(resume, length)
    if isa == "x86_64":
        ac.require(b[:4].hex() == "4885c075" and b[5:10].hex() == "49833e0075",
                   "expected test rax and comparison of result")
        deltas = [5 + int.from_bytes(b[4:5], "little", signed=True),
                  11 + int.from_bytes(b[10:11], "little", signed=True)]
    else:
        first, load, second = [int.from_bytes(b[i:i+4], "little") for i in (0, 4, 8)]
        if isa == "arm64":
            ac.require(first & 0xff00001f == 0xb5000000 and load == 0xf94002e9 and
                       second & 0xff00001f == 0xb5000009, "expected CBNZ x0, LDR x9, CBNZ x9")
            deltas = [((first >> 5) & 0x7ffff)*4, 8 + ((second >> 5) & 0x7ffff)*4]
        else:
            def displacement(word):
                return (((word >> 7) & 1) << 11 | ((word >> 25) & 63) << 5 |
                        ((word >> 8) & 15) << 1)

            # The request loop can use C.BNEZ for the forward status branch.
            if first & 3 != 3:
                half = first & 0xffff
                ac.require(half & 0xf381 == 0xe101, "expected forward C.BNEZ a0")
                delta = (((half >> 10) & 3) << 3 | ((half >> 5) & 3) << 6 |
                         ((half >> 3) & 3) << 1 | ((half >> 2) & 1) << 5)
                length = 10
                load = int.from_bytes(b[2:6], "little")
                second = int.from_bytes(b[6:10], "little")
            else:
                ac.require(first & 0x81fff07f == 0x51063, "expected forward BNEZ a0")
                delta = displacement(first)
            ac.require(load == 0xab283 and second & 0x81fff07f == 0x29063,
                       "expected LD t0, forward BNEZ t0")
            deltas = [delta, length-4+displacement(second)]
    ac.require(all(length <= d < end-resume for d in deltas), "branch outside apply_parent_execution_payload")
    return [resume+d for d in deltas]


@cache
def linked_body(target, preset, member, name):
    raw, relocs = function_image(target, preset, member, name)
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


def transfer(isa, name, start, text, leaf, read, off):
    site = start + off
    resume = site + slot.CALL_BYTES[isa]
    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
    ac.require(dest == leaf and resume + 4 <= start + len(text), f"{name}: incorrect transfer")
    if isa == "riscv64":
        ac.require((site + disp) % 2 == 0, "odd JALR address")
    before = bytes.fromhex(SETUP[isa])
    ac.require(off >= len(before) and text[off-len(before):off] == before, f"{name}: argument setup")
    checks = resume_checks(isa, read, resume, start+len(text))
    return dict(caller=name, entry=start, site=site, resume=resume, rejection_targets=checks,
                displacement=disp, operand=operand.hex(), target=dest,
                caller_sha256=hashlib.sha256(text).hexdigest())


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    os_name, isa = target.split("-")
    reports = []
    for path, preset, accelerated in profiles(directory, target):
        app = path.name.startswith("lantern-")
        if not app and (not all_binaries or "-gloas" not in path.name):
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
            for member in FORKS:
                obj = archive_object(directory, preset, "", member, os_name, isa)
                leaf = named(prefix + f"lantern_{member}_process_builder_exit_request")
                sites = []
                caller = f"lantern_{member}_apply_parent_execution_payload"
                at = named(prefix + caller)
                text = read(at, obj.functions[caller].size)
                offsets = sorted(slot.decoded_calls(isa, text, at, leaf))
                ac.require(len(offsets) == 1, f"{path}: wrong call count in {caller}")
                sites.append(transfer(isa, caller, at, text, leaf, read, offsets[0]))
                name = COUNT
                profile = "lx" if prefix or accelerated else "scalar"
                body = linked_body(target, preset, member, name)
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
                    stem = "process-builder-exit-request"
                    (directory / f"{stem}-{preset}-{member}-{profile}.bin").write_bytes(body)
                entries.append(dict(name=name, fork=member, profile=profile, address=leaf, bias=bias, calls=sites,
                                    body_sha256=hashlib.sha256(body).hexdigest()))
        if COUNT in syms:
            ac.require({x["address"] for x in entries} == syms[COUNT], f"{path}: unbound {COUNT}")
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
