#!/usr/bin/env python3
"""Bind App connection and buffer lookups and all their production calls to executable bytes."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
import check_node_store_slot_linked as slot
from check_active_validator_indices_link import executable_mappings
from check_get_seed_linked import function_image, signed_call
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses

BUFFER = "lantern_app_buf_find"
# Query position in each caller's frame, then the direct call count.
# Each entry uses the same ABI and a 24-byte record followed by the result.
BUFFER_FRAMES = {
    "lantern_app_buf_add": (32, 48, 32, 1),
    "lantern_app_bytes_join": (32, 96, 0, 2),
    "lantern_app_buf_drop": (16, 32, 16, 1),
    "lantern_app_db_append": (16, 32, 16, 1),
    "lantern_app_db_archive": (336, 400, 304, 1),
    "lantern_app_db_state": (128, 192, 96, 2),
    "lantern_app_actions": (32, 96, 0, 2),
    "lantern_app_state_bytes": (80, 144, 48, 1),
    "lantern_app_met_sources": (64, 128, 32, 2),
}
WORK = "lantern_app_work_entry"
WORK_FRAMES = {
    "lantern_app_work": (32, 96, 0, 3),
    "lantern_app_work_data": (32, 96, 0, 1),
    "lantern_app_sigs": (48, 96, 0, 1),
}
API = "lantern_app_api_slot"
ANCHOR = "lantern_app_main"
MET = "lantern_app_met_slot"


def callers(function):
    if function in (BUFFER, WORK):
        frames = WORK_FRAMES if function == WORK else BUFFER_FRAMES
        return {name: info[-1] for name, info in frames.items()}
    if function == API:
        return {"lantern_app_api_action": 3, "lantern_app_api_poll": 5}
    ac.require(function == MET, f"unknown connection helper {function}")
    return {"lantern_app_met_send": 1, "lantern_app_met_answer": 1, "lantern_app_met_poll": 2}


TARGETS = slot.TARGETS
CALL_SIZE = slot.CALL_BYTES


def wrapper(isa, name, function, close=False):
    # Offsets from the frame base of the three-word query. The result follows.
    index = ("x86_64", "arm64", "riscv64").index(isa)
    if function in (BUFFER, WORK):
        frames = WORK_FRAMES if function == WORK else BUFFER_FRAMES
        pos = frames[name][index]
        if isa == "x86_64":
            enc = slot.x86_stack
            setup = enc(0x89, 7, pos) + bytes.fromhex("488b8300100000 488bbbf80f0000")
            setup += enc(0x89, 0, pos + 8) + enc(0xc7, 0, pos + 16) + slot.u32(24)
            setup += enc(0x8d, 6, pos) + enc(0x8d, 2, pos + 24)
            reload_word = enc(0x8b, 1, pos + 24) + bytes.fromhex("31c0 4883f9ff 740b 486bc118 480383f80f0000")
        elif isa == "arm64":
            setup = slot.arm_stack(0xf9000000, 0, pos)
            setup += bytes.fromhex("690248f9 60fe47f9 0a0380d2")
            setup += slot.arm_stack(0xf9000000, 9, pos + 8) + slot.arm_stack(0xf9000000, 10, pos + 16)
            setup += slot.u32(0x910003e1 | (pos << 10)) + slot.u32(0x910003e2 | ((pos + 24) << 10))
            reload_word = slot.arm_stack(0xf9400000, 9, pos + 24)
            reload_word += bytes.fromhex("3f0500b1 80000054 60fe47f9 0a0380d2 20010a9b")
        else:
            setup = slot.rv_store(10, pos)
            setup += bytes.fromhex("8568 a698 83b20800 8568 e118 a698 03b50800 6143")
            setup += slot.rv_store(5, pos + 8) + slot.rv_store(6, pos + 16)
            setup += slot.rv_stack_address(pos, 11) + slot.rv_stack_address(pos + 24, 12)
            reload_word = slot.rv_load(5, pos + 24)
            reload_word += bytes.fromhex("7d53 638b6200 6143 b3826202 8568 e118 a698 03b50800 1695")
        if function == WORK:
            # Preserve both sentinels, otherwise resolve the one-based row in App.Bufs.
            if isa == "x86_64":
                reload_word = slot.x86_stack(0x8b, 0, pos + 24)
                reload_word += bytes.fromhex("4885c0 7414 4883f8ff 740e 48ffc8 486bc018 480383f80f0000")
            elif isa == "arm64":
                reload_word = slot.arm_stack(0xf9400000, 0, pos + 24)
                reload_word += bytes.fromhex("e00000b4 1f0400b1 a0000054 090400d1 60fe47f9 0a0380d2 20010a9b")
            else:
                reload_word = slot.rv_load(10, pos + 24)
                reload_word += bytes.fromhex("19cd fd52 630d5500 9302f5ff 6143 b3826202 8568 e118 a698 03b50800 1695")
        return setup, reload_word
    pos = {"lantern_app_api_action": (32, 96, 0),
           "lantern_app_api_poll": (48, 160, 16),
           "lantern_app_met_send": (48, 112, 16),
           "lantern_app_met_answer": (48, 112, 16),
           "lantern_app_met_poll": (48, 112, 16)}[name][index]
    if close:
        pos = (48, 112, 16)[index]
    api = function == API
    if isa == "x86_64":
        enc = slot.x86_stack
        setup = enc(0x89, 7, pos)
        setup += bytes.fromhex("488b83a8000000 488bbb200b0000" if api else "48c7c004000000 488dbba85c0000")
        setup += enc(0x89, 0, pos + 8) + enc(0xc7, 0, pos + 16) + slot.u32(56 if api else 4200)
        setup += enc(0x8d, 6, pos) + enc(0x8d, 2, pos + 24)
        reload_word = enc(0x8b, 0, pos + 24) + bytes.fromhex("4883f8ff")
    elif isa == "arm64":
        setup = slot.arm_stack(0xf9000000, 0, pos)
        setup += bytes.fromhex("695640f9 609245f9 0a0780d2" if api else "890080d2 10958bd2 6002108b 0a0d82d2")
        setup += slot.arm_stack(0xf9000000, 9, pos + 8) + slot.arm_stack(0xf9000000, 10, pos + 16)
        setup += slot.u32(0x910003e1 | (pos << 10)) + slot.u32(0x910003e2 | ((pos + 24) << 10))
        reload_word = slot.arm_stack(0xf9400000, 0, pos + 24) + slot.u32(0xb100041f)
    else:
        setup = slot.rv_store(10, pos)
        setup += bytes.fromhex("83b2840a 8568 938808b2 a698 03b50800 13038003" if api else
                               "9142 9968 938888ca 33851401 0563 13038306")
        setup += slot.rv_store(5, pos + 8) + slot.rv_store(6, pos + 16)
        setup += slot.rv_stack_address(pos, 11) + slot.rv_stack_address(pos + 24, 12)
        reload_word = slot.rv_load(10, pos + 24) + slot.u16(0x52fd)
    return setup, reload_word


def model_bytes(target, preset, function):
    if function == BUFFER:
        from check_node_find_handle_linked import image
        return image(target, preset, function)
    body, relocations = function_image(target, preset, None, function)
    if target == "linux-riscv64":
        if function == WORK:
            from check_sha256_at_linked import patch_local
            sites = ((8, 24), (16, 32), (40, 56), (68, 12))
            ac.require(relocations == [(off, f".local+0x{dst:x}", "R_RISCV_BRANCH") for off, dst in sites],
                       f"{function}: unexpected lookup branches")
            data = bytearray(body)
            for off, dst in sites:
                patch_local(data, off, "R_RISCV_BRANCH", dst)
            ac.check_riscv_instruction_boundaries(data)
            return bytes(data)
        ac.require(relocations == [(16, ".local+0x20", "R_RISCV_BRANCH"),
                                   (64, ".local+0x48", "R_RISCV_BRANCH")],
                   f"{function}: unexpected RISC-V branches")
        data = bytearray(body)
        for off, instruction, bits in [(16, 0x0062e063, 8), (64, 0x00031063, 4)]:
            ac.require(data[off:off + 4] == slot.u32(instruction), f"{function}: unexpected branch at {off}")
            data[off + 1] |= bits
        ac.check_riscv_instruction_boundaries(data)
        return bytes(data)
    ac.require(not relocations, f"{target}: unexpected {function} relocations")
    return body


def resolve(symbols, name, binary):
    found = symbols.get(name, set())
    ac.require(len(found) == 1, f"{binary}: expected one linked {name} symbol")
    return next(iter(found))


def locate(isa, read, caller, extent, name, leaf, function, needed):
    raw = read(caller, extent)
    calls = []
    offset = 0
    # Close handoffs and ordinary poll lookups can use different scratch offsets.
    closing = ([False, True, True] if name.endswith("_action") else
               [False, True, False, True, True]) if function == API else [False] * needed
    ac.require(len(closing) == needed, f"{name}: inconsistent lookup count")
    for close in closing:
        setup, reload_word = wrapper(isa, name, function, close)
        match = raw.find(setup, offset)
        ac.require(match >= 0, f"{name}: missing lookup record")
        offset = match + len(setup)
        site = caller + offset
        resume = site + CALL_SIZE[isa]
        ac.require(resume + len(reload_word) <= caller + extent and read(resume, len(reload_word)) == reload_word,
                   f"{name}: missing result reload")
        dest, displacement, _ = signed_call(isa, read, site, int(isa == "x86_64"))
        ac.require(dest == leaf, f"{name} at {site:#x}: branch to {dest:#x}, expected {leaf:#x}")
        calls.append(dict(caller=name, entry=caller, site=site, resume=resume, record_size=24,
                          call_bytes=read(site, CALL_SIZE[isa]).hex(), displacement=displacement))
    ac.require(slot.decoded_calls(isa, raw, caller, leaf) == [item["site"] - caller for item in calls],
               f"{name}: incomplete coverage of calls to {function}")
    return calls


def check_target(directory, target, nm="llvm-nm", bodies=False, function=API):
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
            for name, needed in callers(function).items():
                # The accelerated anchor is exported as lx_lantern_app_main.
                # On COFF its bytes may be included in the preceding symbol.
                if name == ANCHOR:
                    extent = len(obj.text) - obj_anchor
                else:
                    sym = obj.functions[name]
                    extent = min(sym.size, obj_anchor - sym.offset) if sym.offset < obj_anchor else sym.size
                sites.extend(locate(isa, read, linked(name), extent,
                                    name, leaf, function, needed))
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
            entries.append(dict(profile=variant, address=leaf, anchor=anchor, modeled_bias=bias,
                                body_sha256=hashlib.sha256(body).hexdigest(), calls=sites))
        if function in symbols:
            ac.require({x["address"] for x in entries} == symbols[function], f"{app}: unbound {function} entry")
        reports.append(dict(target=target, binary=app.name, preset=preset, bindings=entries,
                            sha256=hashlib.sha256(data).hexdigest(), executable_mappings=mappings))
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--target", required=True, choices=TARGETS)
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--write-bodies", action="store_true")
    parser.add_argument("--buffer", action="store_true")
    parser.add_argument("--work-entry", action="store_true")
    args = parser.parse_args()
    for function in ((WORK,) if args.work_entry else (BUFFER,) if args.buffer else (API, MET)):
        for report in check_target(args.directory, args.target, args.nm, args.write_bodies, function):
            print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
