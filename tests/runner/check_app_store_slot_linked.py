#!/usr/bin/env python3
"""Bind the Store time-view helper and App loop to the linked application's bytes."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_app_line_u64_linked import SETUP as DECIMAL_SETUP
from check_active_validator_indices_link import executable_mappings
from check_get_seed_linked import function_image, sign_extend, signed_call
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses

LEAF = "lantern_app_store_slot"
CALLER = "lantern_app_loop"
ANCHOR = "lantern_app_main"
LOG = "lantern_app_line_u64"
TARGETS = [f"{os}-{isa}" for isa, systems in ac.OSES.items() for os in systems]
CALL_SIZE = {"x86_64": 5, "arm64": 4, "riscv64": 8}
ARGUMENTS = {
    "x86_64": "488bbba8080000 4883c708 488d742428",
    "arm64": "605644f9 00200091 e1a30191",
    "riscv64": "8568 9388888a a698 03b50800 2105 2c00",
}
RESUME = {
    "x86_64": "488b442428 483b8308090000",
    "arm64": "e03740f9 698644f9 1f0009eb",
    "riscv64": "2265 8568 93888890 a698 83b20800",
}
UPDATE = {
    "x86_64": "48898308090000",
    "arm64": "608604f9",
    "riscv64": "8568 93888890 a698 23b0a800",
}
LOG_ARGUMENT = {"x86_64": "488b7c2428", "arm64": "e03740f9", "riscv64": "2265"}
RV_BRANCHES = [(12, 76), (24, 76), (56, 68), (72, 36)]


def branch_delta(isa, code):
    if isa == "x86_64":
        ac.require(code[:2] == bytes.fromhex("0f84"), "expected an equal-slot JE")
        return 6 + struct.unpack_from("<i", code, 2)[0]
    word, = struct.unpack("<I", code)
    if isa == "arm64":
        ac.require(word & 0xFF00001F == 0x54000000, "expected an equal-slot B.EQ")
        return 4 * sign_extend((word >> 5) & 0x7FFFF, 19)
    ac.require(word & 0x1FFF07F == 0x00550063, "expected an equal-slot BEQ a0,t0")
    immediate = ((word >> 31) << 12 | ((word >> 7) & 1) << 11 |
                 ((word >> 25) & 63) << 5 | ((word >> 8) & 15) << 1)
    return sign_extend(immediate, 13)


def model_bytes(target, preset):
    body, relocations = function_image(target, preset, None, LEAF)
    if target != "linux-riscv64":
        ac.require(not relocations, "unexpected time-view relocations")
        return body
    expected = [(off, f".local+{dest:#x}", "R_RISCV_BRANCH") for off, dest in RV_BRANCHES]
    ac.require(relocations == expected, "unexpected RV64 time-view relocations")
    image = bytearray(body)
    for off, dest in RV_BRANCHES:
        word, = struct.unpack_from("<I", body, off)
        ac.require(word & 0xFE000F80 == 0 and word & 0x7F == 0x63,
                   f"expected an unrelocated B-type instruction at +{off:#x}")
        delta = dest - off
        immediate = (((delta >> 12 & 1) << 31) | ((delta >> 5 & 63) << 25) |
                     ((delta >> 1 & 15) << 8) | ((delta >> 11 & 1) << 7))
        struct.pack_into("<I", image, off, word | immediate)
    ac.check_riscv_instruction_boundaries(image)
    return bytes(image)


def checked_caller(isa, read, caller, extent, leaf, log_u64, expected_skip):
    raw = read(caller, extent)
    before, after, update, log_arg = (bytes.fromhex(table[isa]) for table in
                                      (ARGUMENTS, RESUME, UPDATE, LOG_ARGUMENT))
    log_arg += bytes.fromhex(DECIMAL_SETUP[isa])
    ac.require(raw.count(before) == 1, "expected one complete Store view and stack output setup")
    site = caller + raw.index(before) + len(before)
    resume = site + CALL_SIZE[isa]
    destination, displacement, _ = signed_call(isa, read, site, int(isa == "x86_64"))
    ac.require(destination == leaf, f"slot call goes to {destination:#x}, expected {leaf:#x}")
    ac.require(read(resume, len(after)) == after, "expected output load and last-slot comparison")
    branch = resume + len(after)
    length = 6 if isa == "x86_64" else 4
    changed = branch + length
    skip = branch + branch_delta(isa, read(branch, length))
    ac.require(changed < skip < caller + extent and skip == expected_skip, "wrong equal-slot exit")
    ac.require(read(changed, len(update)) == update, "expected the slot to update App.last_slot")
    logs = []
    for position in range(changed + len(update), skip - len(log_arg)):
        if read(position, len(log_arg)) != log_arg:
            continue
        call = position + len(log_arg)
        try:
            dest, _, _ = signed_call(isa, read, call, int(isa == "x86_64"))
        except ac.ArtifactError:
            continue
        if dest == log_u64:
            logs.append(call)
    ac.require(len(logs) == 1, "expected one log of the written slot on the changed path")
    return dict(site=site, entry=leaf, resume=resume, skip=skip, log=logs[0],
                call_bytes=read(site, CALL_SIZE[isa]).hex(), displacement=displacement)


def geometry(directory, preset, profile, os_name, isa):
    obj = archive_object(directory, preset, profile, "app", os_name, isa)
    anchor = obj.text_labels[profile + ANCHOR]
    leaf, caller, log = (obj.functions[name] for name in (LEAF, CALLER, LOG))
    raw = ac.chunk(obj.text, caller.offset, caller.size)
    setup = bytes.fromhex(ARGUMENTS[isa])
    ac.require(raw.count(setup) == 1, "wrong number of slot calls in app.o")
    branch = raw.index(setup) + len(setup) + CALL_SIZE[isa] + len(bytes.fromhex(RESUME[isa]))
    if isa == "riscv64":
        relocs = ac.normalize_slice(obj, CALLER).relocations
        targets = [dest for off, dest, kind in relocs if off == branch and kind == "R_RISCV_BRANCH"]
        ac.require(len(targets) == 1 and targets[0].startswith(".local+"), "expected local RV64 skip")
        skip = int(targets[0].split("+", 1)[1], 16)
    else:
        length = 6 if isa == "x86_64" else 4
        skip = branch + branch_delta(isa, raw[branch:branch + length])
    return leaf.offset - anchor, caller.offset - anchor, log.offset - anchor, caller.size, skip


def check_target(directory, target, nm="llvm-nm", bodies=False):
    os_name, isa = target.split("-", 1)
    profiles = ("",) if isa == "riscv64" else ("", "lx_")
    extension = ".exe" if os_name == "windows" else ""
    reports = []
    for preset in ac.PRESETS:
        app = directory / f"lantern-{preset}{extension}"
        data = app.read_bytes()
        symbols = symbol_addresses(app, nm)
        mappings = list(executable_mappings(data, os_name, isa))
        body = model_bytes(target, preset)

        def read(address, size):
            offsets = [pos + address - base for base, extent, pos in mappings
                       if base <= address and address + size <= base + extent]
            ac.require(len(offsets) == 1, f"{app}: no unique RX view of {address:#x}+{size:#x}")
            return ac.chunk(data, offsets[0], size)

        entries = []
        for profile in profiles:
            offsets = geometry(directory, preset, profile, os_name, isa)
            candidates = symbols.get(profile + ANCHOR, set())
            ac.require(len(candidates) == 1, f"{app}: expected one {profile}{ANCHOR}")
            anchor, = candidates
            leaf, caller, log = (anchor + off for off in offsets[:3])
            if isa == "riscv64":
                # Alignment relocations between the leaf and wrapper change the
                # object offsets. ELF retains their independently named entries.
                resolved = []
                for name in (LEAF, CALLER, LOG):
                    found = symbols.get(name, set())
                    ac.require(len(found) == 1, f"{app}: expected one {name} symbol")
                    resolved.append(next(iter(found)))
                leaf, caller, log = resolved
            ac.require(read(leaf, len(body)) == body, f"{app}: linked {profile}slot leaf differs")
            extent, skip = offsets[3:]
            record = checked_caller(isa, read, caller, extent, leaf, log, caller + skip)
            bias = 0
            if isa == "x86_64":
                ac.require(0 < leaf < caller + extent <= 2**47, f"{app}: noncanonical placement")
            elif isa == "arm64":
                ac.require(leaf % 4 == 0 and record["resume"] % 4 == 0, f"{app}: unaligned placement")
            else:
                bias = 0 if leaf >= 0x80000000 else 0x80000000
                ac.require(0x80000000 <= leaf + bias < caller + extent + bias <= 0x100000000
                           and leaf % 2 == record["resume"] % 2 == 0, f"{app}: outside Sail RAM")
            variant = "lx" if profile else "scalar"
            if bodies:
                (directory / f"app-store-slot-{preset}-{variant}.bin").write_bytes(read(leaf, len(body)))
            record.update(profile=variant, caller=caller, anchor=anchor, modeled_bias=bias,
                          body_sha256=hashlib.sha256(body).hexdigest())
            entries.append(record)
        for name, field in ((LEAF, "entry"), (CALLER, "caller")):
            if name in symbols:
                ac.require({entry[field] for entry in entries} == symbols[name], f"{app}: unbound {name}")
        reports.append(dict(target=target, binary=app.name, preset=preset, bindings=entries,
                            sha256=hashlib.sha256(data).hexdigest(), executable_mappings=mappings))
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--target", required=True, choices=TARGETS)
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--write-bodies", action="store_true")
    args = parser.parse_args()
    for report in check_target(args.directory, args.target, args.nm, args.write_bodies):
        print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
