#!/usr/bin/env python3
"""Bind finalized-slot bodies and pointer calls to actual linked binaries."""

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_active_validator_indices_link import executable_mappings
from check_get_seed_linked import function_image, signed_call
from check_sha256_short_linked import symbol_addresses

LEAF = "lantern_finalized_slot"
TARGETS = [f"{os}-{isa}" for isa, systems in ac.OSES.items() for os in systems]
SETUP = {"x86_64": bytes.fromhex("488d7d40"),
         "arm64": bytes.fromhex("80020191"),
         "riscv64": bytes.fromhex("13050904")}
CALL_BYTES = {"x86_64": 5, "arm64": 4, "riscv64": 8}
CALLS_PER_FORK = dict(zip(ac.FORKS, (1, 1, 2, 2, 4, 4, 5, 2)))


def occurrences(data, pattern):
    pos = 0
    while (pos := data.find(pattern, pos)) != -1:
        yield pos
        pos += len(pattern)


def body_image(target, preset):
    expected = None
    for fork in ac.FORKS:
        raw, relocations = function_image(target, preset, fork, LEAF)
        if target == "linux-riscv64":
            ac.require(relocations == [(12, ".local+0x14", "R_RISCV_BRANCH")],
                       "unexpected finalized-slot branch relocation")
            ac.require(raw[12:16] == bytes.fromhex("63000600"), "unexpected unlinked BEQ")
            raw = raw[:12] + bytes.fromhex("63040600") + raw[16:]
            ac.check_riscv_instruction_boundaries(raw)
        else:
            ac.require(not relocations, "unexpected finalized-slot relocation")
        if expected is None:
            expected = raw
        ac.require(expected == raw, "fork finalized-slot images differ")
    return expected


def x86_setup(data, pos):
    for lea, load, width in ((b"\x48\x8d\x74\x24", b"\x48\x8b\x44\x24", 1),
                             (b"\x48\x8d\xb4\x24", b"\x48\x8b\x84\x24", 4)):
        if not data.startswith(lea, pos):
            continue
        at = pos + len(lea)
        disp = data[at:at + width]
        slot = int.from_bytes(disp, "little", signed=True)
        site = at + width
        resume = site + 5
        if not data.startswith(load + disp + bytes.fromhex("4883f8ff"), resume):
            continue
        branch = resume + len(load) + width + 4
        tag = data[branch:branch + 2]
        if tag[0] in (0x74, 0x75) or tag in (b"\x0f\x84", b"\x0f\x85"):
            return site, slot, tag[0] == 0x74 or tag == b"\x0f\x84"
    return None


def arm_setup(data, pos):
    if pos + 20 > len(data):
        return None
    arg, _, load, cmp, branch = struct.unpack_from("<IIIII", data, pos)
    if arg & 0xFFC003FF != 0x910003E1 or cmp != 0xB100041F:
        return None
    slot = (arg >> 10) & 0xFFF
    if load != 0xF94003E0 | ((slot // 8) << 10):
        return None
    if branch & 0xFF00001F not in (0x54000000, 0x54000001):
        return None
    return pos + 4, slot, branch & 1 == 0


def rv_setup(data, pos):
    if pos + 20 > len(data):
        return None
    arg, = struct.unpack_from("<H", data, pos)
    if arg & 0xE01F != 0x000C:
        return None
    slot = ((arg >> 7) & 15) << 6 | ((arg >> 11) & 3) << 4 | ((arg >> 5) & 1) << 3 | ((arg >> 6) & 1) << 2
    load, cmp, branch = struct.unpack_from("<HII", data, pos + 10)
    expected = 0x6502 | ((slot >> 5 & 1) << 12) | ((slot >> 3 & 3) << 5) | ((slot >> 6 & 7) << 2)
    if load != expected or cmp != 0x00150313:
        return None
    if branch & 0x1FFF07F not in (0x00030063, 0x00031063):
        return None
    return pos + 2, slot, branch & 0x1000 == 0


SETUP_DECODE = {"x86_64": x86_setup, "arm64": arm_setup, "riscv64": rv_setup}


def bind(path, target, body, multiplicity, nm):
    os_name, isa = target.split("-", 1)
    data = path.read_bytes()
    mappings = list(executable_mappings(data, os_name, isa))
    entries = set()
    for base, extent, pos in mappings:
        for index in occurrences(ac.chunk(data, pos, extent), body):
            entry = base + index
            ac.require(entry % (1 if isa == "x86_64" else 4) == 0,
                       f"{path}: unaligned entry {entry:#x}")
            entries.add(entry)
    ac.require(len(entries) == len(ac.FORKS) * multiplicity,
               f"{path}: found {len(entries)} finalized-slot bodies")
    if nm:
        names = symbol_addresses(path, nm)
        if LEAF in names:
            ac.require(entries == names[LEAF], f"{path}: unexpected finalized-slot symbol addresses")

    calls = []
    for base, extent, pos in mappings:
        text = ac.chunk(data, pos, extent)
        read = lambda address, length: ac.chunk(text, address - base, length)
        for index in occurrences(text, SETUP[isa]):
            decoded = SETUP_DECODE[isa](text, index + len(SETUP[isa]))
            if decoded is None:
                continue
            offset, slot, defers = decoded
            site = base + offset
            dest, displacement, _ = signed_call(isa, read, site, int(isa == "x86_64"))
            ac.require(dest in entries, f"{path}: caller at {site:#x} resolves to {dest:#x}")
            ac.require(slot > 0 and slot % 8 == 0, f"{path}: invalid stack output offset {slot}")
            calls.append(dict(site=site, entry=dest, resume=site + CALL_BYTES[isa],
                              store_epoch_offset=64, stack_output_offset=slot,
                              defers_overflow=defers, displacement=displacement))
    counts = Counter(call["entry"] for call in calls)
    wanted = Counter(CALLS_PER_FORK.values())
    ac.require(Counter(counts.values()) == Counter({n: count * multiplicity for n, count in wanted.items()}),
               f"{path}: missing or extra finalized-slot calls, got {sorted(counts.values())}")
    ac.require(sum(c["defers_overflow"] for c in calls) == 3 * multiplicity,
               f"{path}: unexpected early-pruning overflow branches")
    return dict(target=target, binary=path.name, sha256=hashlib.sha256(data).hexdigest(),
                entries=sorted(entries), body_sha256=hashlib.sha256(body).hexdigest(), calls=calls)


def check_target(directory, target, nm=None, write_bodies=False):
    os_name, isa = target.split("-", 1)
    extension = ".exe" if os_name == "windows" else ""
    profiles = ("", "-bls-off") if isa == "riscv64" else ("", "-bls-off", "-sha", "-bls-off-sha")
    for preset in ac.PRESETS:
        body = body_image(target, preset)
        app = directory / f"lantern-{preset}{extension}"
        yield bind(app, target, body, 1 if isa == "riscv64" else 2, nm)
        for fork in ac.FORKS:
            for profile in profiles:
                runner = directory / f"runner-{preset}-{fork}{profile}{extension}"
                yield bind(runner, target, body, 1, nm)
        if write_bodies:
            (directory / f"finalized-slot-{preset}.bin").write_bytes(body)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--target", required=True, choices=TARGETS)
    parser.add_argument("--nm")
    parser.add_argument("--write-bodies", action="store_true")
    args = parser.parse_args()
    try:
        for report in check_target(args.directory, args.target, args.nm, args.write_bodies):
            print(json.dumps(report, sort_keys=True))
    except (ValueError, OSError, ac.ArtifactError) as error:
        raise SystemExit(str(error)) from error


if __name__ == "__main__":
    main()
