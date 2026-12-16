#!/usr/bin/env python3
"""Bind two-table block lookups and their callers across all forks."""
import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
import check_node_store_slot_linked as slot
from check_get_seed_linked import function_image, profiles, signed_call
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses


ROOT = "lantern_block_lookup"


def callers(fork, isa):
    # Stack offset of the 88-byte temporary in each caller.
    x, arm = isa == "x86_64", isa == "arm64"
    base = 32 if x else 96 if arm else 0
    i = ac.FORKS.index(fork)
    single = i >= ac.FORKS.index("electra")
    result = {
        "validate_beacon_attestation_gossip": base + (80 if single else 96) + (16 if x else 0),
        "validate_beacon_aggregate_and_proof_gossip": base + (208 if x else 192),
        "validate_beacon_block_gossip": base + (128 if x else 112) - (16 if fork == "gloas" else 0),
    }
    if "bellatrix" in ac.FORKS[:i+1] and fork != "gloas":
        result["validate_blinded_block_gossip"] = base + (128 if x else 112)
    if fork in ("deneb", "electra", "fulu"):
        result["header_checks"] = 16 if isa == "riscv64" else 32
    if fork in ("fulu", "gloas"):
        result.update(node_gossip=base+144, validate_proposer_preferences_gossip=base+240)
    if fork == "gloas":
        result.update(node_gossip_held=96 if arm else 0, validate_data_column_sidecar_gossip=base+(208 if arm else 192),
                      validate_partial_data_column_sidecar_gossip=base+16,
                      validate_execution_payload_envelope_gossip=base+272,
                      validate_payload_attestation_message_gossip=base+64,
                      validate_execution_payload_bid_gossip=base+304)
    return {"lantern_" + k: v for k, v in result.items()}


@cache
def image(target, preset, name):
    code, relocs = function_image(target, preset, "fulu", name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    branches = [(8, 24), (84, 96), (104, 124), (108, 136), (120, 4), (132, 4), (140, 4)]
    from check_sha256_at_linked import patch_local
    ac.require(relocs == [(i, f".local+{to:#x}", "R_RISCV_BRANCH") for i, to in branches],
               f"{name}: unexpected branch destinations")
    data = bytearray(code)
    for i, to in branches:
        patch_local(data, i, "R_RISCV_BRANCH", to)
    ac.check_riscv_instruction_boundaries(data)
    return bytes(data)


def wrapper(isa, q, preset):
    # Check the root copy, both descriptors, signed step, initial cursor,
    # output pointer, missing sentinel, node index and both metadata loads.
    size = 576 if preset == "mainnet" else 328
    if isa == "x86_64":
        def dest(reg):
            if not q:
                return bytes([0x48, 0x8d, 0x04 | reg << 3, 0x24])
            return (bytes([0x48, 0x8d, (0x44 if q < 128 else 0x84) | reg << 3, 0x24])
                    + q.to_bytes(1 if q < 128 else 4, "little"))
        stride = slot.u32(size)
        before = dest(1) + bytes.fromhex(
            "f30f6f02 f30f6f4a10 f30f7f01 f30f7f4910 4c8b8710010000 4803bf08010000"
            "4c8b4e30 488b5628 4801f2 48897948 48895150 4c894130 4d01c1 4c894920 48c74128")
        before += struct.pack("<i", -size) + bytes.fromhex("48c7413830000000 49ffc8 4d69c0") + stride
        before += bytes.fromhex("4c01c7 4883793000 480f44fa 4889ce 4883c140")
        after = dest(6) + bytes.fromhex(
            "488b4640 4883f8ff 7450 4c8b4e30 4c39c8 7326 49ffc9 4929c1 4c89c8 4d69c9") + stride
        after += bytes.fromhex(
            "4c034e48 498b89d0000000 4d8b4140 ba02000000 eb2b 4c29c8 486bc030 48034650"
            "488b4820 4c8b4028 48c7c0ffffffff ba01000000 eb0a 31d2 b902000000 4531c0")
    elif isa == "arm64":
        before = slot.u32(0x910003e3 | q << 10) + bytes.fromhex(
            "504440a9 704400a9 504441a9 704401a9 08a450a9 0000088b 2aac42a9 22000a8b 608804a9 2b010b8b")
        before += slot.u32(0xd280000c | size << 5) + bytes.fromhex(
            "e8030ccb 0a0680d2 6b2002a9 692803a9 290500f1 20010c9b 0020829a e10303aa 63000191")
        after = slot.u32(0x910003e8 | q << 10) + bytes.fromhex(
            "002140f9 1f0400b1 a0020054 091940f9 1f0009eb 42010054 290500d1 200100cb")
        after += slot.u32(0xd280000a | size << 5) + bytes.fromhex(
            "092540f9 09240a9b 226940f9 232140f9 410080d2 0c000014 090009cb 0a0680d2 082940f9"
            "29210a9b 220d42a9 00008092 210080d2 04000014 010080d2 420080d2 030080d2")
    else:
        before = slot.u32(0x10693 | q << 20) + bytes.fromhex(
            "03380600 83388600 23b00601 23b41601 03380601 83388601 23b80601 23bc1601"
            "83328510 03330511 33055500 83b38502 03be0503 33867500 23b4a604 23b8c604 23b86602"
            "330ec301 23b0c603")
        before += slot.u32(0x293 | (4096-size) << 20) + bytes.fromhex(
            "23b45602 93030003 23bc7602 63160300 13050600 6f000001 1303f3ff 33836202 33056540 93850600 93860604")
        after = slot.u32(0x10293 | q << 20) + bytes.fromhex(
            "03b50204 1303f0ff 630e6504 03b30203 63766502 1303f3ff 3305a340")
        after += slot.u32(0x393 | size << 20) + bytes.fromhex(
            "03b38204 b3037502 33037300 0336030d 83360304 93052000 6f008003 33036540 93030003"
            "83b20205 b3037302 33837200 03360302 83368302 1305f0ff 93051000 6f000001 93050000 13062000 93060000")
    return q+64, before, after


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
            profile = "lx" if prefix or accelerated else "scalar"
            forks = ac.FORKS
            anchors = {f: named(prefix + f"lantern_{f}_node_import") for f in forks}
            for member in forks:
                obj = get_object(directory, preset, "", member, os_name, isa)

                def address(name):
                    if isa != "riscv64":
                        anchor = f"lantern_{member}_node_import"
                        return anchors[member] + obj.functions[name].offset - obj.functions[anchor].offset
                    if name.startswith("lantern_validate_") or name == "lantern_node_gossip":
                        return named(f"lantern_{member}_" + name.removeprefix("lantern_"))
                    owners = sorted(anchors[f] for f in forks if name == ROOT or name in callers(f, isa))
                    values = sorted(syms[name])
                    ac.require(len(values) == len(owners), f"{path}: {name} multiplicity")
                    return values[owners.index(anchors[member])]

                name = ROOT
                leaf = address(name)
                sites = []
                for caller, q in callers(member, isa).items():
                    start = address(caller)
                    text = read(start, obj.functions[caller].size)
                    positions = slot.decoded_calls(isa, text, start, leaf)
                    ac.require(len(positions) == 1, f"{path}: wrong {caller} sites {positions}")
                    for off in positions:
                        out, before, after = wrapper(isa, q, preset)
                        site = start + off
                        resume = site + slot.CALL_BYTES[isa]
                        dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                        ac.require(dest == leaf and (isa != "riscv64" or (site + disp) % 2 == 0),
                                   f"{path}: wrong transfer to {name}")
                        ac.require(off >= len(before) and text[off-len(before):off] == before and
                                   read(resume, len(after)) == after, f"{path}: wrong {caller} setup")
                        sites.append(dict(caller=caller, entry=start, site=site, resume=resume,
                                          displacement=disp, operand=operand.hex(), output_offset=out))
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
                entries.append(dict(name=name, profile=profile, address=leaf, bias=bias, calls=sites, member=member,
                                    body_sha256=hashlib.sha256(body).hexdigest()))
        for name in (ROOT,):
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
