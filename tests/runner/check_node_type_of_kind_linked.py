#!/usr/bin/env python3
"""Bind the JSON kind directory and both descriptor adapters across all forks."""
import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import sys
import struct

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_app_line_base64url_linked import constant_ranges, table_address
import check_node_store_slot_linked as slot
from check_get_seed_linked import function_image, profiles, signed_call
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses


KIND = "lantern_node_type_of_kind"


def linked_body(target, preset, fork, name):
    body, relocs = function_image(target, preset, fork, name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(body)
    return body


# Compare, save arguments, construct the query, then test status and the
# displacement before restoring every JSON argument. The two final spans
# differ only in the status returned on an unknown kind.
ADAPTERS = {
    "arm64": (
        "fd7bbba9fd0300911f8800f182020054e10b01a9e31302a9e01b00f9e0c30091",
        "e12300f9e2e30091",
        "400100b5e91f40f9090100b4e02340f9000009cbe10b41a9e31342a9",
        "fd7bc5a8c0035fd6200780d2fd7bc5a8c0035fd6",
        "fd7bc5a8c0035fd6c00680d2fd7bc5a8c0035fd6",
    ),
    "riscv64": (
        "5d7186e093022002637455042ee032e436e83aec2af00810",
        "2ef83010",
        "15e1a2726380020242753305554082652266c2666267",
        "86606161828013059003866061618280",
        "86606161828013056003866061618280",
    ),
    "x86_64": (
        "4883ec484883ff22736748893424488954240848894c24104c8944241848897c2420488d7c2420",
        "4889742430488d542428",
        "4885c0752f488b4424284885c07425488b7c24304829c7488b3424488b542408488b4c24104c8b442418",
        "4883c448c3b8390000004883c448c3",
        "4883c448c3b8360000004883c448c3",
    ),
}


def expected_names(fork):
    # NODE_JSON order. A null entry is an unavailable type in this fork.
    types = [
        "SignedBeaconBlock", "BeaconState", "SignedVoluntaryExit",
        "ProposerSlashing", "AttesterSlashing", "SignedBLSToExecutionChange",
        "Attestation", "SingleAttestation", "Attestations",
        "SignedBlindedBeaconBlock", "BlobSidecar", "DataColumnSidecar",
        "SignedAggregateAndProof", "SyncCommitteeMessage", "SyncCommitteeContribution",
        "SignedContributionAndProof", "BeaconCommitteeSubscription", "SyncCommitteeSubscription",
        "ProposerPreparation", "BeaconBlock", "BlockContents",
        "LightClientBootstrap", "LightClientUpdate", "LightClientFinalityUpdate",
        "LightClientOptimisticUpdate", "SignedValidatorRegistrationV1", "BlindedBeaconBlock",
        "SignedBuilderBid", "SignedExecutionPayloadEnvelope", "PayloadAttestationMessage",
        "PayloadAttestation", "SignedExecutionPayloadBid", "SignedProposerPreferences",
        "ExecutionPayloadEnvelope",
    ]
    rank = ac.FORKS.index(fork)
    if rank == 0:
        for k in (13, 14, 15, 17, 21, 22, 23, 24):
            types[k] = None
    if rank < 2:
        types[9], types[26] = "SignedBeaconBlock", "BeaconBlock"
    if rank < 3:
        types[5] = None
    if rank < 4:
        types[20] = None
    if rank < 5:
        types[7] = None
    if rank not in (4, 5):
        types[10] = None
    if rank < 6:
        types[11] = None
    if rank < 2 or rank == 7:
        types[27] = None
    if rank == 7:
        types[9], types[26] = None, None
    else:
        types[28:] = [None] * 6
    return types


def directory(data, os_name, addr, fork):
    # The directory immediately follows the public SSZ root table. Check
    # the name and header displacements in that table independently of the
    # NODE_JSON constants used to emit the directory.
    ranges = [(addr - base, off) for base, size, off in constant_ranges(data, os_name)
              if base <= addr and addr + 34 * 8 <= base + size]
    ac.require(len(ranges) == 1 and addr % 8 == 0, f"{fork}: invalid directory mapping")
    distance, off = ranges[0]
    pos = off + distance
    entries = struct.unpack_from("<34Q", data, pos)
    candidates = []
    for count in range(1, min(512, (distance - 8) // 16) + 1):
        root = pos - 8 - count * 16
        if struct.unpack_from("<Q", data, root)[0] != count:
            continue
        names = {}
        first = struct.unpack_from("<Q", data, root + 8)[0]
        for i in range(count):
            hd, nd = struct.unpack_from("<QQ", data, root + 8 + 16 * i)
            if hd != first - i * 48 or not (0 < nd < hd <= root - off):
                break
            end = data.find(b"\0", root - nd, root)
            if end < 0:
                break
            name = data[root-nd:end]
            if name in names or not name.isascii() or not name:
                break
            if struct.unpack_from("<Q", data, root - hd + 8)[0] != (count - i) * 48:
                break
            names[name] = pos - root + hd
        if len(names) == count:
            candidates.append(names)
    ac.require(len(candidates) == 1, f"{fork}: expected one SSZ root directory")
    for k, name in enumerate(expected_names(fork)):
        expected = candidates[0].get(name.encode()) if name else 0
        ac.require(entries[k] == expected, f"{fork}: wrong descriptor for kind {k} ({name})")
    return hashlib.sha256(data[pos:pos+272]).hexdigest()


def transfer(isa, fork, caller, start, text, leaf, read, target, data, os_name):
    calls = slot.decoded_calls(isa, text, start, leaf)
    targets = slot.decoded_calls(isa, text, start, target)
    ac.require(len(calls) == len(targets) == 1, f"{caller}: missing or ambiguous transfers")
    before, args, after, enc, dec = map(bytes.fromhex, ADAPTERS[isa])
    suffix = dec if caller.endswith("_decode") else enc
    size = slot.CALL_BYTES[isa]
    pos, next_call = calls[0], targets[0]
    ac.require(text[:len(before)] == before and text[pos-len(args):pos] == args and
               text[pos+size:next_call] == after and
               text[next_call+size:next_call+size+len(suffix)] == suffix, f"{caller}: invalid adapter")
    for index, dest in ((pos, leaf), (next_call, target)):
        actual, _, _ = signed_call(isa, read, start+index, int(isa == "x86_64"))
        ac.require(dest == actual, f"{caller}: incorrect linked transfer")
    table = table_address(isa, start+len(before), text[len(before):pos-len(args)])
    digest = directory(data, os_name, table, fork)
    return [dict(caller=caller, entry=start, site=start+pos, resume=start+pos+size,
                 target=leaf, table=table, directory_sha256=digest, json=target)]


def anchor(fork):
    return f"lantern_{fork}_node_produce_block"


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

        entries = []
        for prefix in (("", "lx_") if app and isa != "riscv64" else ("",)):
            forks = ac.FORKS
            addresses = sorted(named(prefix + anchor(f)) for f in forks)
            for fork in forks:
                key = anchor(fork)
                base = named(prefix + key)
                obj = get_object(directory, preset, "", fork, os_name, isa)

                def address(sym):
                    if sym == key:
                        return base
                    if isa != "riscv64":
                        return base + obj.functions[sym].offset - obj.functions[key].offset
                    # RISC-V relaxation moves individual local labels. Pair
                    # each occurrence with the producer in the same fork.
                    values = sorted(syms.get(sym, ()))
                    ac.require(len(values) == len(addresses), f"{path}: {sym} multiplicity")
                    return values[addresses.index(base)]

                name = KIND
                leaf = address(name)
                sites = []
                for suffix, target_name in (("node_json", "lantern_json_encode_ssz"),
                                            ("node_json_decode", "lantern_json_decode")):
                    caller = f"lantern_{fork}_{suffix}"
                    start = named(prefix + caller)
                    text = read(start, obj.functions[caller].size)
                    sites.extend(transfer(isa, fork, caller, start, text, leaf, read,
                                          named(prefix + target_name), raw, os_name))
                profile = "lx" if prefix or accelerated else "scalar"
                body = linked_body(target, preset, fork, name)
                ac.require(body == linked_body(target, preset, "phase0", name),
                           f"{name}: fork-dependent instructions")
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
                    stem = "node-type-of-kind"
                    (directory / f"{stem}-{preset}-{profile}.bin").write_bytes(body)
                entries.append(dict(name=name, fork=fork, profile=profile, address=leaf, bias=bias, calls=sites,
                                    body_sha256=hashlib.sha256(body).hexdigest()))
        for name in (KIND,):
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
