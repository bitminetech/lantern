#!/usr/bin/env python3
"""Match each Seen key capacity query to its fork, caller, stack slot and linked body."""

from functools import cache
import hashlib
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_active_validator_indices_link import executable_mappings
from check_get_seed_linked import function_image, signed_call
from check_metrics_observe_linked import mapped_reader
from check_node_store_slot_linked import (
    CALL_BYTES, arm_stack, decoded_calls, rv_load, rv_stack_address, rv_store, u16, u32, x86_stack,
)
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses

LEAF = "lantern_seen_key_room"
# Stack offsets for the output word. The ARM64 entry also records the size
# of the local area following the 96 bytes of saved registers. RV64 uses
# the last eight bytes of the frame, after ra and s1 through s10.
SLOTS = {
    "voluntary_exit": (96, 112, 200, 64),
    "proposer_slashing": (64, 104, 152, 16),
    "bls_to_execution_change": (112, 128, 216, 80),
    "beacon_attestation": (96, 104, 184, 48),
    "beacon_aggregate_and_proof": (192, 152, 280, 144),
    "sync_committee_message": (64, 96, 136, 16),
    "sync_committee_contribution_and_proof": (240, 264, 312, 176),
    "attester_slashing": (96, 136, 184, 48),
    "beacon_block": (112, 144, 200, 64),
    "blinded_block": (112, 144, 200, 64),
    "blob_sidecar": (80, 120, 168, 32),
    "data_column_sidecar": (80, 120, 168, 32),
    "payload_attestation_message": (48, 104, 152, 16),
}


def expected(fork):
    index = ac.FORKS.index(fork)
    names = {"voluntary_exit", "proposer_slashing", "beacon_attestation",
             "beacon_aggregate_and_proof", "attester_slashing", "beacon_block"}
    if index >= 1:
        names.update(("sync_committee_message", "sync_committee_contribution_and_proof"))
    if 2 <= index < 7:
        names.add("blinded_block")
    if index >= 3:
        names.add("bls_to_execution_change")
    if index >= 4:
        names.add(("blob_sidecar", "blob_sidecar", "data_column_sidecar",
                   "payload_attestation_message")[index - 4])
    return names


def wrapper(isa, fork, name):
    slots = SLOTS[name]
    if name == "beacon_attestation" and fork in ("electra", "fulu", "gloas"):
        slots = (80, 104, 168, 32)
    if name == "beacon_block" and fork == "gloas":
        slots = (96, 120, 184, 48)
    x, a, r, locals_size = slots
    if isa == "x86_64":
        return x, bytes.fromhex("488d7b08") + x86_stack(0x8d, 6, x), x86_stack(0x8b, 0, x)
    if isa == "arm64":
        ac.require(96 <= a <= 96 + locals_size - 8, "output overlaps saved registers or caller")
        return a, u32(0x91002260) + u32(0x910003e1 | (a << 10)), arm_stack(0xf9400000, 0, a)
    return r, u32(0x00848513) + rv_stack_address(r), rv_load(10, r)


def rv_room_frame(slot):
    """Match ENTER and require the result to follow the last saved register."""
    size = slot + 8
    ac.require(96 <= size <= 512 and size % 16 == 0, "invalid Seen caller frame")
    imm = -size
    alloc = u16(0x6101 | ((imm & 512) << 3) | ((imm & 16) << 2) |
                ((imm & 64) >> 1) | ((imm & 384) >> 4) | ((imm & 32) >> 3))
    saved = (1, 9, *range(18, 27))  # ra, s1-s10
    return alloc + b"".join(rv_store(reg, size - 96 + 8 * i) for i, reg in enumerate(saved))


@cache
def sites(directory, target, preset, fork, prefix):
    os_name, isa = target.split("-")
    obj = archive_object(directory, preset, prefix, fork, os_name, isa)
    leaf = obj.text_labels[LEAF]
    body, relocations = function_image(target, preset, fork, LEAF)
    ac.require(not relocations and obj.text[leaf:leaf + len(body)] == body, f"{target}: archive leaf differs")
    transfers = set(decoded_calls(isa, obj.text, 0, leaf))
    for r in obj.relocations:
        if r.target.removeprefix("_") == LEAF:
            ac.require(ac._canonical_reloc_kind(isa, r.kind) in
                       {"rel32", "call", "R_RISCV_CALL", "R_RISCV_CALL_PLT"}, "unexpected key room relocation")
            transfers.add(r.offset - (isa == "x86_64"))
    matched = {}
    offsets = sorted(set(obj.text_labels[k] for k in obj.text_labels if k.startswith(("lantern_", "lx_lantern_"))))
    for name in sorted(expected(fork)):
        label = f"{prefix}lantern_{fork}_validate_{name}_gossip"
        # The RV64 linker consumes alignment padding before the local body.
        pos = obj.functions[label].offset if isa == "riscv64" else obj.text_labels[label]
        end = next((o for o in offsets if o > pos), len(obj.text))
        local = [s for s in transfers if pos <= s < end]
        ac.require(len(local) == 1, f"{target}: expected one call in {label}, got {local}")
        site = local[0]
        slot, before, after = wrapper(isa, fork, name)
        if isa == "riscv64":
            ac.require(obj.text.startswith(rv_room_frame(slot), pos), f"{label}: invalid Seen output frame")
        resume = site + CALL_BYTES[isa]
        ac.require(obj.text[site-len(before):site] == before and
                   obj.text[resume:resume+len(after)] == after, f"{target}: wrong pointer or reload in {label}")
        matched[site] = (label, site - pos, slot, before, after)
    ac.require(matched.keys() == transfers, f"{target}/{fork}: unbound calls to {LEAF}")
    return body, tuple(matched.values())


def bind(binary, target, preset, app, nm):
    os_name, isa = target.split("-")
    data = binary.read_bytes()
    read = mapped_reader(data, tuple(executable_mappings(data, os_name, isa)), binary)
    names = symbol_addresses(binary, nm)
    entries = set()
    calls = []
    for prefix in (("", "lx_") if app and isa != "riscv64" else ("",)):
        for fork in ac.FORKS:
            body, locations = sites(binary.parent, target, preset, fork, prefix)
            destinations = set()
            for label, delta, slot, before, after in locations:
                named = names.get(label, ())
                ac.require(len(named) == 1, f"{binary}: missing or ambiguous {label}")
                entry = next(iter(named))
                if isa == "riscv64":
                    frame = rv_room_frame(slot)
                    ac.require(read(entry, len(frame)) == frame, f"{binary}: wrong frame for {label}")
                site = entry + delta
                resume = site + CALL_BYTES[isa]
                ac.require(read(site - len(before), len(before)) == before and
                           read(resume, len(after)) == after, f"{binary}: wrong pointer ABI at {site:#x}")
                dest, disp, _ = signed_call(isa, read, site, int(isa == "x86_64"))
                ac.require(read(dest, len(body)) == body, f"{binary}: {label} resolves to wrong body")
                destinations.add(dest)
                calls.append(dict(caller=label, site=site, resume=resume, entry=dest,
                                  displacement=disp, stack_output_offset=slot, view_offset=8))
            ac.require(len(destinations) == 1 and entries.isdisjoint(destinations),
                       f"{binary}: {prefix}{fork} calls do not share their own leaf")
            entries.update(destinations)
    if LEAF in names:
        ac.require(entries == names[LEAF], f"{binary}: unmatched local entries")
    return dict(target=target, binary=binary.name, sha256=hashlib.sha256(data).hexdigest(),
                entries=sorted(entries), calls=calls)


def check_target(directory, target, nm, write_bodies=False):
    os_name, isa = target.split("-")
    extension = ".exe" if os_name == "windows" else ""
    profiles = ("", "-bls-off") if isa == "riscv64" else ("", "-bls-off", "-sha", "-bls-off-sha")
    bodies = set()
    for preset in ac.PRESETS:
        yield bind(directory / f"lantern-{preset}{extension}", target, preset, True, nm)
        for fork in ac.FORKS:
            bodies.add(sites(directory, target, preset, fork, "")[0])
            for profile in profiles:
                runner = directory / f"runner-{preset}-{fork}{profile}{extension}"
                yield bind(runner, target, preset, False, nm)
    ac.require(len(bodies) == 1, f"{target}: divergent key room body")
    if write_bodies:
        (directory / "seen-key-room.bin").write_bytes(bodies.pop())


if __name__ == "__main__":
    import argparse
    import json
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target")
    parser.add_argument("--nm", default="llvm-nm")
    args = parser.parse_args()
    for record in check_target(Path("build") / args.target, args.target, args.nm, True):
        print(json.dumps(record, sort_keys=True))
