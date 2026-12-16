#!/usr/bin/env python3
"""Match each Seen bit capacity query to its fork, caller, stack slot and linked body."""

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
    CALL_BYTES, arm_stack, decoded_calls, rv_load, rv_stack_address, u32, x86_stack,
)
from check_seen_key_room_linked import rv_room_frame
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses

LEAF = "lantern_seen_bits_room"
# Stack offsets for the output word. The ARM64 entry also records the size
# of the local area following the 96 bytes of saved registers. RV64 uses
# the last eight bytes of the frame, after ra and s1 through s10.
SLOTS = {
    "beacon_aggregate_and_proof": (192, 152, 280, 144),
    "sync_committee_contribution_and_proof": (240, 264, 312, 176),
}


def expected(fork):
    if fork == "phase0":
        return {"beacon_aggregate_and_proof"}
    return set(SLOTS)


def wrapper(isa, fork, name):
    slots = SLOTS[name]
    x, a, r, locals_size = slots
    if isa == "x86_64":
        return x, bytes.fromhex("488d7b18") + x86_stack(0x8d, 6, x), x86_stack(0x8b, 0, x)
    if isa == "arm64":
        ac.require(96 <= a <= 96 + locals_size - 8, "output overlaps saved registers or caller")
        return a, u32(0x91006260) + u32(0x910003e1 | (a << 10)), arm_stack(0xf9400000, 0, a)
    return r, u32(0x01848513) + rv_stack_address(r), rv_load(10, r)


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
                       {"rel32", "call", "R_RISCV_CALL", "R_RISCV_CALL_PLT"}, "unexpected bits room relocation")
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
                                  displacement=disp, stack_output_offset=slot, view_offset=24))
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
    ac.require(len(bodies) == 1, f"{target}: divergent bits room body")
    if write_bodies:
        (directory / "seen-bits-room.bin").write_bytes(bodies.pop())


if __name__ == "__main__":
    import argparse
    import json
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target")
    parser.add_argument("--nm", default="llvm-nm")
    args = parser.parse_args()
    for record in check_target(Path("build") / args.target, args.target, args.nm, True):
        print(json.dumps(record, sort_keys=True))
