#!/usr/bin/env python3
"""Check linked committee counts, every incoming call and the entire seed and lookup paths."""
import argparse
from functools import cache
import hashlib
import json
import struct
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
import check_node_store_slot_linked as slot
from check_sha256_at_linked import patch_local
from check_get_seed_linked import function_image, profiles, signed_call
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses


import check_get_seed_linked as seed
import check_committee_key_linked as key
import check_committee_find_linked as find

ROOT = "lantern_get_committee_count_per_slot"
FORKS = key.FORKS


def callers(fork):
    names = ["get_beacon_committee", "get_proposer_head", "node_attester_duties",
             "validate_beacon_aggregate_and_proof_gossip", "validate_beacon_attestation_gossip",
             "process_attestation" if fork == "phase0" else "attestation_memo"]
    if fork == "gloas":
        names += ["compute_ptc", "boost_committee"]
    return ["lantern_" + n for n in names]


def linked(target, preset, member, start, read, addresses):
    isa = target.split("-")[1]
    raw, relocs = function_image(target, preset, member, ROOT)
    body = bytearray(raw)
    edges = []
    for off, name, kind in relocs:
        if name.startswith(".local+"):
            ac.require(isa == "riscv64", "unexpected local relocation")
            patch_local(body, off, kind, int(name.split("+")[1], 16))
            continue
        ac.require(name in addresses, f"unexpected direct callee {name}")
        dest, delta, field = signed_call(isa, read, start, off)
        site = start + off - int(isa == "x86_64")
        ac.require(dest == addresses[name] and (isa != "riscv64" or site + delta == dest),
                   f"{target}/{member}: mismatched {name} target")
        body[off:off+len(field)] = field
        edges.append(dict(name=name, site=site, displacement=delta, target=dest,
                          operand=field.hex(), resume=site+slot.CALL_BYTES[isa]))
    ac.require([c["name"] for c in edges] == [seed.SEED, key.ROOT, find.ROOT],
               "incomplete committee count callee graph")
    if isa == "riscv64":
        ac.check_riscv_instruction_boundaries(body)
    ac.require(read(start, len(body)) == body, f"{target}/{member}: changed instructions")
    return bytes(body), edges


def save_span(directory, preset, profile, intervals, read):
    # Preserve relative placement for all PC-relative instructions, including the
    # scalar SHA constants. No code outside the checked dependency closure runs.
    start = min(p for p, n in intervals)
    stop = max(p+n for p, n in intervals)
    ac.require(stop-start <= 32 << 20, "unexpected linked span")
    data = bytearray(stop-start)
    for p, n in intervals:
        data[p-start:p-start+n] = read(p, n)
    with (directory / f"get-committee-count-per-slot-{preset}-{profile}.bin").open("wb") as f:
        f.write(struct.pack("<Q", len(data)))
        for p, n in intervals[::7]:
            f.write(struct.pack("<Q", p-start))
        f.write(data)


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    os_name, isa = target.split("-")
    reports = []
    get_object = cache(archive_object)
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

        seeds = seed.check(path, target, preset, directory.parent, nm, accelerated)["bindings"]
        entries = []
        for prefix in (("", "lx_") if app and isa != "riscv64" else ("",)):
            profile = "lx" if prefix or accelerated else "scalar"
            intervals = []
            forks = FORKS
            anchors = {f: named(prefix + f"lantern_{f}_node_import") for f in forks}
            for member in forks:
                obj = get_object(directory, preset, "", member, os_name, isa)

                stem = prefix + "lantern_" + member + "_"
                owner = named(stem+"get_committee_count_per_slot")
                def address(name):
                    if isa != "riscv64":
                        return owner + obj.functions[name].offset - obj.functions[ROOT].offset
                    if name not in (key.ROOT, find.ROOT, "lantern_attestation_memo", "lantern_boost_committee"):
                        return named(stem + name.removeprefix("lantern_"))
                    symbols = sorted(syms[name])
                    owners = sorted(anchors[f] for f in FORKS if name in
                                    get_object(directory, preset, "", f, os_name, isa).functions)
                    ac.require(len(symbols) == len(owners), f"{path}: {name} multiplicity")
                    return symbols[owners.index(anchors[member])]

                mode = "accelerated" if profile == "lx" else "scalar"
                cert, = [b for b in seeds if b["fork"] == member and b["profile"] == mode]
                places = {seed.SEED: cert["seed"], key.ROOT: address(key.ROOT), find.ROOT: address(find.ROOT)}
                body, edges = linked(target, preset, member, owner, read, places)
                kb = key.image(target, preset, member, key.ROOT)
                fb = find.image(target, preset, find.ROOT)
                for name, data in ((key.ROOT, kb), (find.ROOT, fb)):
                    ac.require(read(places[name], len(data)) == data, f"{path}: changed {name}")
                fetch_extent = len(body)
                if isa == "riscv64":
                    # Sail can fetch a full 32-bit word at the final aligned C.JR.
                    ac.require(owner % 4 == 0, f"{path}: unaligned committee count")
                    fetch_extent = (len(body)+3) & ~3
                    ac.require(len(read(owner, fetch_extent)) == fetch_extent,
                               f"{path}: incomplete fetch span")
                parts = [(owner, fetch_extent), (places[key.ROOT], len(kb)), (places[find.ROOT], len(fb))]
                parts.extend((cert[k], cert[k+"_extent"]) for k in ["seed", "mix", "short", "crypto"])
                intervals.extend(parts)
                bias = cert["sail_placement"]["relocation_bias"] if isa == "riscv64" else 0
                if isa == "riscv64":
                    ac.require(all(0x80000000 <= p+bias <= 0x100000000-n for p, n in parts),
                               f"{path}: inconsistent RISC-V RAM placement")
                # Layout.Ordered uses offsets from the RANDAO entry, ending after
                # the scalar SHA leaf. Include the possible trailing Sail fetch.
                base = cert["mix"]
                sha_bytes, seed_bytes, key_bytes, find_bytes = {
                    "x86_64": (1200, 105, 166, 189),
                    "arm64": (896, 104, 180, 276),
                    "riscv64": (1344, 118, 172, 272),
                }[isa]
                stop = cert["crypto"] + sha_bytes
                ac.require(len(kb) == key_bytes and len(fb) == find_bytes and
                           cert["crypto_extent"] == sha_bytes and
                           0 <= base+bias < stop+bias <= 2**64 and
                           base < cert["short"] < cert["seed"] and
                           cert["seed"] + seed_bytes <= places[key.ROOT] and
                           places[key.ROOT] + key_bytes <= places[find.ROOT] and
                           places[find.ROOT] + find_bytes <= owner and
                           owner + fetch_extent <= cert["crypto"],
                           f"{path}: invalid committee-count placement")
                if isa != "x86_64":
                    ac.require(all((p+bias) % 4 == 0 for p, _ in parts[:3]),
                               f"{path}: misaligned committee code")
                layout = dict(base=base+bias, size=stop-base, shortOffset=cert["short"]-base,
                              seedOffset=cert["seed"]-base, keyOffset=places[key.ROOT]-base,
                              findOffset=places[find.ROOT]-base, entryOffset=owner-base)
                incoming = []
                for caller in callers(member):
                    start = address(caller)
                    text = read(start, obj.functions[caller].size)
                    positions = slot.decoded_calls(isa, text, start, owner)
                    ac.require(len(positions) == 1, f"{path}: {member} {caller} sites {positions}")
                    site = start+positions[0]
                    dest, disp, field = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == owner and (isa != "riscv64" or site+disp == dest),
                               f"{path}: wrong incoming transfer")
                    incoming.append(dict(caller=caller, entry=start, site=site, target=dest,
                                         displacement=disp, operand=field.hex(), resume=site+slot.CALL_BYTES[isa],
                                         caller_sha256=hashlib.sha256(text).hexdigest()))
                entries.append(dict(name=ROOT, profile=profile, fork=member, address=owner, bias=bias,
                                    fetch_extent=fetch_extent, layout=layout,
                                    body_sha256=hashlib.sha256(body).hexdigest(),
                                    calls=incoming, callees=edges, seed=cert))
            if bodies and app:
                save_span(directory, preset, profile, intervals, read)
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
