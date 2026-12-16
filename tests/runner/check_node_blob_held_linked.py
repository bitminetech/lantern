#!/usr/bin/env python3
"""Bind the blob lookup to linked callers and both core profiles."""
import argparse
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

LOOKUP = "lantern_node_blob_held"
# Each entry gives the call count and the aligned start of the 64-byte
# lookup area relative to SP in the x86, Arm and RISC-V frames.
LAYOUT = {
    "lantern_node_recon_sidecar_done": (1, 32, 96, 0),
    "lantern_node_publish_sidecar_done": (1, 32, 96, 0),
    "lantern_node_sidecar_next": (1, 32, 96, 0),
    "lantern_node_sidecar_of": (1, 16, 32, 16),
    "lantern_node_db_sidecars": (1, 32, 96, 0),
    "lantern_node_archive": (1, 32, 96, 0),
    "lantern_node_event": (2, 80, 144, 48),
    "lantern_node_request": (4, 208, 272, 208),
    "lantern_node_reconstruct_due": (2, 64, 144, 48),
}
CALLS = {name: (LOOKUP,) * layout[0] for name, layout in LAYOUT.items()}


def image(target, preset, name):
    code, relocs = function_image(target, preset, None, name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    from check_sha256_at_linked import patch_local
    sites = ((12, 24), (116, 124), (136, 8))
    ac.require(relocs == [(off, f".local+0x{dst:x}", "R_RISCV_BRANCH") for off, dst in sites],
               f"{name}: unexpected loop branches")
    code = bytearray(code)
    for off, dst in sites:
        patch_local(code, off, "R_RISCV_BRANCH", dst)
    ac.check_riscv_instruction_boundaries(code)
    return bytes(code)


def wrapper(raw, name, isa):
    # Recover the frame independently of the lookup. The scratch space may
    # overlap inactive fork and current-slot temporaries, never saved registers.
    shape = {"arm64": slot.arm_wrapper, "x86_64": slot.x86_wrapper, "riscv64": slot.rv_wrapper}[isa]
    prologue, local, _, _, _ = shape(raw, name)
    tmp = LAYOUT[name][{"x86_64": 1, "arm64": 2, "riscv64": 3}[isa]]
    extra = slot.NODE_FORK_LOCALS[isa] if name in slot.NODE_FORK_CALLERS else 0
    floor = {"x86_64": 32, "arm64": 96, "riscv64": 0}[isa]
    if name == "lantern_node_sidecar_of":
        # FRAME saves no general registers. Preserve both DB fallback words
        # and, on Arm, the frame chain below them.
        floor = 32 if isa == "arm64" else 16
    ac.require(tmp >= floor and tmp + 64 <= local + 48 + extra, f"{name}: bad lookup frame")
    # Copy all four root words and the full index, count and stride. Resolve
    # only nonzero results, with Node_blobs at 256 and a row stride of 72.
    if isa == "x86_64":
        stack = slot.x86_stack
        before = b"".join((bytes.fromhex("488b47") + bytes([j]) if j else bytes.fromhex("488b07"))
                          + stack(0x89, 0, tmp + j) for j in range(0, 32, 8))
        before += stack(0x89, 6, tmp + 48) + bytes.fromhex("488b8308010000")
        before += stack(0x89, 0, tmp + 32) + stack(0xc7, 0, tmp + 40) + slot.u32(72)
        before += bytes.fromhex("488bbb00010000 4801df") + stack(0x8d, 6, tmp) + stack(0x8d, 2, tmp + 56)
        after = stack(0x8b, 0, tmp + 56)
        after += bytes.fromhex("486bc848 48038b00010000 488d4c0bb8 4885c0 480f45c1")
    elif isa == "arm64":
        def pair(j):
            return slot.u32(0xa9002be9 | (((tmp + j) // 8) << 15))

        before = bytes.fromhex("092840a9") + pair(0) + bytes.fromhex("092841a9") + pair(16)
        before += slot.arm_stack(0xf9000000, 1, tmp + 48) + bytes.fromhex("602650a9 0a0980d2") + pair(32)
        before += bytes.fromhex("6002008b") + slot.u32(0x910003e1 | (tmp << 10))
        before += slot.u32(0x910003e2 | ((tmp + 56) << 10))
        after = slot.arm_stack(0xf9400000, 0, tmp + 56)
        after += bytes.fromhex("698240f9 0a0980d2 0b0400d1 69250a9b 1f0000f1 6902098b 20119f9a")
    else:
        before = b"".join(slot.u32(0x53283 | (j << 20)) + slot.rv_store(5, tmp + j)
                          for j in range(0, 32, 8))
        before += slot.rv_store(11, tmp + 48) + bytes.fromhex("83b28410") + slot.rv_store(5, tmp + 32)
        before += bytes.fromhex("93028004") + slot.rv_store(5, tmp + 40) + bytes.fromhex("03b50410 2695")
        before += slot.rv_stack_address(tmp) + slot.rv_stack_address(tmp + 56, 12)
        after = slot.rv_load(10, tmp + 56)
        after += bytes.fromhex("9302f5ff 13038004 b3826202 03b30410 9a92 a692 3335a000 3305a040 33755500")
    return prologue, tmp, before, after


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
        syms = symbol_addresses(path, nm)

        def named(name):
            choices = syms.get(name, ())
            ac.require(len(choices) == 1, f"{path}: expected one {name}")
            return next(iter(choices))

        entries = []
        for prefix in (("", "lx_") if app and isa != "riscv64" else ("",)):
            obj = archive_object(directory, preset, prefix, "common", os_name, isa)
            anchor = prefix + slot.ANCHOR
            base = named(anchor) - obj.text_labels[anchor]

            def entry(name):
                if isa == "riscv64":
                    return named(name)
                return base + obj.functions[name].offset

            leaves = {name: entry(name) for name in (LOOKUP,)}
            verified = {name: [] for name in leaves}
            for caller, expected in CALLS.items():
                symbol = obj.functions[caller]
                start = entry(caller)
                text = read(start, symbol.size)
                sites = []
                for name, leaf in leaves.items():
                    frame, record, before, after = wrapper(ac.chunk(obj.text, symbol.offset, symbol.size), caller, isa)
                    ac.require(text.startswith(frame), f"{path}: {caller} frame changed")
                    setup = slot.locate(text, before, 1) if name in expected else []
                    actual = slot.decoded_calls(isa, text, start, leaf)
                    ac.require(actual == setup, f"{path}: {caller} transfers {actual} to {name}, setups {setup}")
                    sites.extend((off, name) for off in setup)
                sites.sort()
                ac.require(tuple(fn for _, fn in sites) == expected, f"{path}: {caller} sites {sites}")
                for off, name in sites:
                    site = start + off
                    resume = site + slot.CALL_BYTES[isa]
                    ac.require(read(resume, len(after)) == after, f"{path}: {caller} wrong result reload")
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == leaves[name],
                               f"{path}: {caller} wrong destination")
                    ac.require(isa != "riscv64" or (site + disp) % 2 == 0, "odd JALR address")
                    verified[name].append(dict(caller=caller, entry=start, site=site, resume=resume,
                                               displacement=disp, operand=operand.hex(), query_offset=record,
                                               output_offset=record+56))
            profile = "lx" if prefix or accelerated else "scalar"
            for name, leaf in leaves.items():
                body = image(target, preset, name)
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
                entries.append(dict(name=name, profile=profile, address=leaf, bias=bias, calls=verified[name],
                                    body_sha256=hashlib.sha256(body).hexdigest()))
        for name in (LOOKUP,):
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
