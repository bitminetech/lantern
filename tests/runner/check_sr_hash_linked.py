#!/usr/bin/env python3
"""Check each state pair hash, serial SHA body and caller adapter at its linked address."""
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

from check_sha256_at_linked import expected_sha, linked_image, write_certificates, SHA
from functools import cache
import struct

LEAF = "lantern_sr_hash"
FORKS = ac.FORKS
ROOT_FN = "lantern_merkle_root"
MERKLE = "lantern_is_valid_merkle_branch"
GET_DOMAIN = "lantern_get_domain"
DOMAIN = "lantern_compute_domain"
FORK_DATA = "lantern_compute_fork_data_root"


def fork_body(target, preset, fork, entry, leaf):
    from check_node_pending_linked import link_local_branches
    isa = target.split("-")[1]
    ac.require(entry - leaf == (64 if isa == "riscv64" else 80), "unexpected tail layout")
    image, relocs = function_image(target, preset, fork, FORK_DATA)
    body = bytearray(image)
    if isa == "x86_64":
        ac.require(relocs == [(81, LEAF, "rel32")] and body[80] == 0xe9, "missing tail jmp")
        struct.pack_into("<i", body, 81, leaf - entry - 85)
    elif isa == "arm64":
        ac.require(relocs == [(84, LEAF, "call")] and body[84:88] == bytes.fromhex("00000014"),
                   "missing tail b")
        struct.pack_into("<I", body, 84, 0x14000000 | (((leaf - entry - 84) // 4) & 0x3ffffff))
    else:
        ac.require(relocs == [(8, ".local+0x78", "R_RISCV_BRANCH"), (116, LEAF, "R_RISCV_JAL")]
                   and body[116:120] == bytes.fromhex("6f000000"), "missing tail jal")
        body = bytearray(link_local_branches(body, relocs[:1]))
        d = leaf - entry - 116
        word = ((d & 0x100000) << 11) | ((d & 0x7fe) << 20) | ((d & 0x800) << 9) | (d & 0xff000)
        struct.pack_into("<I", body, 116, word | 0x6f)
        ac.check_riscv_instruction_boundaries(body)
    return bytes(body)


# Each adapter saves the output address, stages the two inputs at area+3384,
# then passes pair, length (area+3448), header (area+3360), output.
ADAPTER = {
    "x86_64": bytes.fromhex("4889d1 498d86380d0000 f30f6f07 f30f6f4f10 f30f7f00 f30f7f4810 "
                           "4883c020 f30f6f06 f30f6f4e10 f30f7f00 f30f7f4810 498d96200d0000 488d7a18 488d7258"),
    "arm64": bytes.fromhex("e30302aa e2823491 49600091 104440a9 304500a9 104441a9 304501a9 "
                          "29810091 304440a9 304500a9 304441a9 304501a9 40600091 41600191"),
    "riscv64": bytes.fromhex("b286 0566 130606d2 5696 93028601 03380500 83388500 23b00201 23b41201 "
                            "03380501 83388501 23b80201 23bc1201 93820202 03b80500 83b88500 23b00201 "
                            "23b41201 03b80501 83b88501 23b80201 23bc1201 13058601 93058605"),
}
SERIAL = "crypto_sr_sha256"


def get_callers(fork):
    names = ["indexed_attestation_valid", "block_sig_entry", "verify_signed", "verify_signed_cached",
             "node_produce_check", "check_header_signature", "randao_step", "verify_block_signature"]
    if fork != "phase0":
        names.extend(["process_sync_aggregate", "validate_sync_committee_contribution_and_proof_gossip"])
    if FORKS.index(fork) < FORKS.index("deneb"):
        names.append("process_voluntary_exit")
    if FORKS.index(fork) >= FORKS.index("electra"):
        names.append("node_attestation_sig")
    if fork == "gloas":
        names.extend(["is_valid_indexed_payload_attestation", "verify_execution_payload_bid_signature",
                      "verify_execution_payload_envelope_signature"])
    return names


def get_body(target, preset, fork, start, entry):
    from check_node_pending_linked import link_local_branches
    isa = target.split("-")[1]
    image, relocs = function_image(target, preset, fork, GET_DOMAIN)
    body = bytearray(image)
    ac.require(start-entry == (144 if isa == "riscv64" else 96), "wrong get_domain placement")
    if isa == "x86_64":
        ac.require(relocs == [(33, DOMAIN, "rel32")] and body[32:] == bytes.fromhex("e900000000"),
                   "expected tail jmp")
        struct.pack_into("<i", body, 33, entry-start-37)
    elif isa == "arm64":
        ac.require(relocs == [(36, DOMAIN, "call")] and body[36:] == bytes.fromhex("00000014"),
                   "expected tail B")
        struct.pack_into("<I", body, 36, 0x14000000 | (((entry-start-36)//4) & 0x3ffffff))
    else:
        ac.require(relocs == [(12, ".local+0x14", "R_RISCV_BRANCH"), (32, DOMAIN, "R_RISCV_JAL")]
                   and body[32:] == bytes.fromhex("6f000000"), "expected tail JAL x0")
        body = bytearray(link_local_branches(body, relocs[:1]))
        d = entry-start-32
        word = ((d & 0x100000) << 11) | ((d & 0x7fe) << 20) | ((d & 0x800) << 9) | (d & 0xff000)
        struct.pack_into("<I", body, 32, word | 0x6f)
        ac.check_riscv_instruction_boundaries(body)
    return bytes(body)


def domain_callers(fork):
    names = ["get_domain", "is_valid_deposit_signature", "node_backfill"]
    if FORKS.index(fork) >= FORKS.index("bellatrix") and fork != "gloas":
        names.append("node_produce_bid")
    if FORKS.index(fork) >= FORKS.index("capella"):
        names.extend(["process_bls_to_execution_change", "validate_bls_to_execution_change_gossip"])
    if FORKS.index(fork) >= FORKS.index("deneb"):
        names.extend(["process_voluntary_exit", "validate_voluntary_exit_gossip"])
    if fork == "gloas":
        names.extend(["is_valid_builder_deposit_signature", "validate_proposer_preferences_gossip"])
    return names


def check_domain(target, preset, fork, leaf, fd, sha, stem, named, syms, obj, origin, read):
    isa = target.split("-")[1]
    entry = named(stem + "compute_domain")
    ac.require(entry - leaf == (192 if isa == "riscv64" else 176), "wrong domain entry")
    expected, relocs = function_image(target, preset, fork, DOMAIN)
    direct = [(at, kind) for at, name, kind in relocs if name == FORK_DATA]
    ac.require(len(direct) == 1, "missing call to fork data")
    patched = linked_image(expected, [(at, SHA if name == FORK_DATA else name, kind)
                                      for at, name, kind in relocs], isa, entry, fd)
    ac.require(entry + len(patched) <= sha and read(entry, len(patched)) == patched,
               f"{stem}: wrong domain body")
    dest, delta, _ = signed_call(isa, read, entry, direct[0][0])
    ac.require(dest == fd and (isa != "riscv64" or entry+32+delta == fd), "wrong fork data call")
    calls = callers(target, preset, fork, stem, named, syms, obj, origin, read, entry, domain_callers(fork))
    return entry, patched, calls


def callers(target, preset, fork, stem, named, syms, obj, origin, read, entry, names):
    isa = target.split("-")[1]
    calls = []
    for name in names:
        label = "lantern_" + name
        fn = obj.functions[label]
        if stem + name in syms:
            start = named(stem + name)
        elif isa == "riscv64":
            start = min((a for a in syms.get(label, ()) if a > named(stem + "get_domain")), default=0)
            ac.require(start, f"{stem}: missing {name}")
        else:
            start = origin + fn.offset
        code = read(start, fn.size)
        tail = name == "get_domain"
        if tail:
            expected = get_body(target, preset, fork, start, entry)
            ac.require(expected == code, f"{stem}: wrong get_domain code or tail destination")
            off = 36 if isa == "arm64" else 32
            site, dest = start+off, entry
            operand = code[off+int(isa == "x86_64"):]
            disp = entry-site-(5 if isa == "x86_64" else 0)
        else:
            sites = slot.decoded_calls(isa, code, start, entry)
            ac.require(len(sites) == 1, f"{stem}{name}: expected one call, got {sites}")
            site = start + sites[0]
            dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
        ac.require(dest == entry and (isa != "riscv64" or site+disp == entry), "wrong domain call")
        calls.append(dict(caller=stem+name, entry=start, site=site, target=dest,
                          resume=None if tail else site+slot.CALL_BYTES[isa], displacement=disp,
                          operand=operand.hex(), caller_sha256=hashlib.sha256(code).hexdigest()))
    return calls


def check_merkle(target, preset, fork, leaf, sha, stem, named, syms, obj, origin, read):
    isa = target.split("-")[1]
    entry = named(stem + "is_valid_merkle_branch")
    ac.require(entry - leaf == (384 if isa == "riscv64" else 320), "unexpected branch placement")
    image, relocs = function_image(target, preset, fork, MERKLE)
    direct = [(at, kind) for at, name, kind in relocs if name == LEAF]
    ac.require(len(direct) == 1, "expected one hash call")
    if isa == "riscv64":
        # The loop back edge uses an uncompressed JAL with rd=x0.
        ac.require(relocs[-1] == (212, ".local+0x48", "R_RISCV_JAL") and
                   image[212:216] == bytes.fromhex("6f000000"), "wrong loop back edge")
        image = bytearray(image)
        d = (72 - 212) & 0x1fffff
        word = ((d & 0x100000) << 11) | ((d & 0x7fe) << 20) | ((d & 0x800) << 9) | (d & 0xff000)
        struct.pack_into("<I", image, 212, word | 0x6f)
        relocs = relocs[:-1]
    patched = linked_image(image, [(at, SHA if name == LEAF else name, kind)
                                   for at, name, kind in relocs], isa, entry, leaf)
    ac.require(entry + len(patched) <= sha and read(entry, len(patched)) == patched,
               f"{stem}: wrong Merkle branch body")
    at = direct[0][0]
    dest, delta, _ = signed_call(isa, read, entry, at)
    ac.require(dest == leaf and (isa != "riscv64" or entry+at+delta == leaf), "wrong hash destination")
    names = [] if fork in ("fulu", "gloas") else ["process_deposit"]
    if fork in ("deneb", "electra"):
        names.append("verify_blob_sidecar_inclusion_proof")
    sites = callers(target, preset, fork, stem, named, syms, obj, origin, read, entry, names)
    return entry, patched, sites


def check_root(target, preset, fork, leaf, sha, stem, named, syms, obj, origin, read):
    isa = target.split("-")[1]
    entry = leaf + (736 if isa == "riscv64" else 624)
    if ROOT_FN in syms:
        ac.require(entry in syms[ROOT_FN], "unexpected frontier root placement")
    image, relocs = function_image(target, preset, fork, ROOT_FN)
    direct = [(at, kind) for at, name, kind in relocs if name == LEAF]
    ac.require(len(direct) == 1, "expected one hash call")
    if isa == "riscv64":
        # The loop back edge uses an uncompressed JAL with rd=x0.
        ac.require(relocs[-1] == (240, ".local+0x58", "R_RISCV_JAL") and
                   image[240:244] == bytes.fromhex("6f000000"), "wrong loop back edge")
        image = bytearray(image)
        d = (88 - 240) & 0x1fffff
        word = ((d & 0x100000) << 11) | ((d & 0x7fe) << 20) | ((d & 0x800) << 9) | (d & 0xff000)
        struct.pack_into("<I", image, 240, word | 0x6f)
        relocs = relocs[:-1]
    patched = linked_image(image, [(at, SHA if name == LEAF else name, kind)
                                   for at, name, kind in relocs], isa, entry, leaf)
    ac.require(entry + len(patched) <= sha and read(entry, len(patched)) == patched,
               f"{stem}: wrong frontier root body")
    at = direct[0][0]
    dest, delta, _ = signed_call(isa, read, entry, at)
    ac.require(dest == leaf and (isa != "riscv64" or entry+at+delta == leaf), "wrong hash destination")
    name = "initialize_beacon_state_from_eth1"
    start = named(stem + name)
    code = read(start, obj.functions["lantern_" + name].size)
    sites = slot.decoded_calls(isa, code, start, entry)
    ac.require(len(sites) == 2, f"{stem}: missing deposit or validator root call")
    calls = []
    for depth, off in zip((32, 40), sites):
        site = start + off
        dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
        ac.require(dest == entry and (isa != "riscv64" or site+disp == entry), "wrong root target")
        # The Phase0 initializer passes a pointer to its local depth word.
        if isa == "arm64":
            adapter = struct.pack("<III", 0xd2800009 | depth << 5, 0xf90053e9, 0x910283e2)
        elif isa == "x86_64":
            adapter = bytes.fromhex("48c7442460") + struct.pack("<I", depth) + bytes.fromhex("488d542460")
        else:
            adapter = struct.pack("<IHH", depth << 20 | 0x293, 0xe096, 0x0090)
        ac.require(adapter in code[off-32:off], f"{stem}: missing depth {depth} adapter")
        calls.append(dict(caller=stem+name, entry=start, site=site, target=dest, depth=depth,
                          resume=site+slot.CALL_BYTES[isa], displacement=disp,
                          operand=operand.hex(), caller_sha256=hashlib.sha256(code).hexdigest()))
    return entry, patched, calls


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False, fork_data=False, domain=False, get_domain=False, merkle=False, merkle_root=False):
    domain = domain or get_domain
    fork_data = fork_data or domain
    os_name, isa = target.split("-")
    reports = []
    callee = expected_sha(directory.parent, target, os_name, isa, False)
    alias = ac.parse_object((directory / "deps/crypto-sr-sha256.o").read_bytes(), os_name, isa)
    original = ac.parse_object((directory / "deps/crypto-sha256.o").read_bytes(), os_name, isa)
    # RV64 object alignment and local branch relocations are resolved by the linker.
    # Compare the two objects before relocation and each linked body with the proof image.
    ac.require(alias.text == original.text and alias.text_labels.get(SERIAL, alias.text_labels.get("_" + SERIAL)) == 0,
               f"{target}: serial alias is not the pinned SHA implementation")
    objects = cache(archive_object)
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
        for prefix in (("", "lx_") if app and isa != "riscv64" else (("lx_" if accelerated else ""),)):
            profile = "lx" if prefix else "scalar"
            blob = bytearray()
            sha = named((prefix if app else "") + SERIAL)
            ac.require(read(sha, len(callee)) == callee, f"{path}: serial SHA bytes differ")
            for fork in (("phase0",) if merkle_root else FORKS):
                stem = (prefix if app else "") + "lantern_" + fork + "_"
                obj = objects(directory, preset, prefix, fork, os_name, isa)
                branch = named(stem + "state_branch")
                origin = branch - obj.functions["lantern_state_branch"].offset
                leaf = origin + obj.functions[LEAF].offset
                if isa == "riscv64":
                    leaf = max((a for a in syms.get(LEAF, ()) if a < branch), default=0)
                    ac.require(leaf, f"{path}: missing hash entry")
                expected, relocs = function_image(target, preset, fork, LEAF)
                offsets = [at for at, name, kind in relocs if name == SERIAL]
                ac.require(len(offsets) == 1, f"{path}: missing unique serial SHA call")
                renamed = [(at, SHA if name == SERIAL else name, k) for at, name, k in relocs]
                ac.require((expected, renamed) == function_image(target, preset, "gloas", "lantern_sha256_at"),
                           f"{path}: hash body or relocation does not match the shared proof")
                code = read(leaf, len(expected))
                ac.require(code == linked_image(expected, renamed, isa, leaf, sha),
                           f"{path}: relocated hash body differs at {leaf:#x}")
                dest, delta, _ = signed_call(isa, read, leaf, offsets[0])
                ac.require(dest == sha and leaf + len(code) <= sha, f"{path}: SHA target or order")
                call = leaf + offsets[0] - int(isa == "x86_64")
                ac.require(isa == "x86_64" or (leaf % 4 == sha % 4 == 0), f"{path}: alignment")
                ac.require(isa != "x86_64" or 0 < leaf < sha < 2**47 - len(callee), f"{path}: canonical PC")
                bias = 0x80000000 if isa == "riscv64" and leaf < 0x80000000 else 0
                if isa == "riscv64":
                    ac.require(0x80000000 <= leaf+bias < sha+bias <= 0x100000000-len(callee)
                               and leaf % 8 == sha % 8 == 0 and call+delta == sha, f"{path}: Sail RAM or JALR")
                    ac.check_riscv_instruction_boundaries(code)
                counts = {"sr_levels": 1, "sr_post": 2, "state_branch": 1}
                if fork == "phase0":
                    counts.clear()
                elif fork == "gloas":
                    counts.update(sr_spine=2, sr_level=1, sr_top=2)
                else:
                    counts.update(sr_root=1)
                calls = []
                for name, count in counts.items():
                    label = "lantern_" + name
                    fn = obj.functions[label]
                    start = origin + fn.offset
                    if isa == "riscv64" and name != "state_branch":
                        start = max((a for a in syms.get(label, ()) if leaf < a < branch), default=0)
                    ac.require(leaf < start <= branch, f"{path}: missing {stem}{name}")
                    caller = read(start, fn.size)
                    sites = slot.decoded_calls(isa, caller, start, leaf)
                    ac.require(len(sites) == count, f"{path}: {stem}{name} calls at {sites}")
                    for off in sites:
                        adapter = ADAPTER[isa]
                        ac.require(off >= len(adapter) and caller[off-len(adapter):off] == adapter,
                                   f"{path}: unexpected pair adapter for {stem}{name} at {off}")
                        site = start + off
                        dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                        ac.require(dest == leaf and (isa != "riscv64" or site+disp == leaf),
                                   f"{path}: wrong state hash target")
                        calls.append(dict(caller=stem + name, entry=start, site=site, target=dest,
                                          resume=site+slot.CALL_BYTES[isa], displacement=disp,
                                          operand=operand.hex(), caller_sha256=hashlib.sha256(caller).hexdigest()))
                if merkle or merkle_root:
                    check = check_root if merkle_root else check_merkle
                    address, image, sites = check(
                        target, preset, fork, leaf, sha, stem, named, syms, obj, origin, read)
                    entries.append(dict(name=ROOT_FN if merkle_root else MERKLE, fork=fork, profile=profile, address=address, bias=bias,
                                        tail=leaf, sha=sha, sha_bytes_sha256=hashlib.sha256(callee).hexdigest(),
                                        tail_sha256=hashlib.sha256(code).hexdigest(), calls=sites,
                                        code_bytes=len(image), body_sha256=hashlib.sha256(image).hexdigest()))
                    if bodies and app:
                        combined = read(leaf, address-leaf) + image
                        blob += struct.pack("<QQQQ", leaf % 4096, len(combined), sha-leaf, len(callee))
                        blob += combined + callee
                    continue
                if fork_data:
                    fd = named(stem + "compute_fork_data_root")
                    wrapper = fork_body(target, preset, fork, fd, leaf)
                    ac.require(fd+len(wrapper) <= sha and read(fd, len(wrapper)) == wrapper,
                               f"{path}: wrong fork data body at {fd:#x}")
                    inbound = []
                    for name in ("compute_domain", "compute_fork_digest"):
                        start = named(stem + name)
                        caller = read(start, obj.functions["lantern_" + name].size)
                        sites = slot.decoded_calls(isa, caller, start, fd)
                        ac.require(len(sites) == 1, f"{path}: {stem}{name} calls at {sites}")
                        site = start + sites[0]
                        dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                        ac.require(dest == fd and (isa != "riscv64" or site+disp == fd),
                                   f"{path}: wrong fork data target")
                        inbound.append(dict(caller=stem + name, entry=start, site=site, target=dest,
                                            resume=site+slot.CALL_BYTES[isa], displacement=disp,
                                            operand=operand.hex(), caller_sha256=hashlib.sha256(caller).hexdigest()))
                    if domain:
                        address, domain_bytes, sites = check_domain(
                            target, preset, fork, leaf, fd, sha, stem, named, syms, obj, origin, read)
                        nested = {}
                        if get_domain:
                            nested = dict(domain=address, domain_sha256=hashlib.sha256(domain_bytes).hexdigest())
                            address = named(stem + "get_domain")
                            domain_bytes = get_body(target, preset, fork, address, nested["domain"])
                            ac.require(address+len(domain_bytes) <= sha and
                                       read(address, len(domain_bytes)) == domain_bytes, "wrong get_domain body")
                            sites = callers(target, preset, fork, stem, named, syms, obj, origin, read,
                                            address, get_callers(fork))
                        entries.append(dict(**nested, name=GET_DOMAIN if get_domain else DOMAIN, fork=fork, profile=profile, address=address, bias=bias,
                                            fork_data=fd, tail=leaf, sha=sha,
                                            sha_bytes_sha256=hashlib.sha256(callee).hexdigest(),
                                            fork_data_sha256=hashlib.sha256(wrapper).hexdigest(),
                                            tail_sha256=hashlib.sha256(code).hexdigest(), calls=sites,
                                            code_bytes=len(domain_bytes),
                                            body_sha256=hashlib.sha256(domain_bytes).hexdigest()))
                        if bodies and app:
                            combined = read(leaf, address-leaf) + domain_bytes
                            blob += struct.pack("<QQQQ", leaf % 4096, len(combined), sha-leaf, len(callee))
                            blob += combined + callee
                        continue
                    entries.append(dict(name=FORK_DATA, fork=fork, profile=profile, address=fd, bias=bias,
                                        tail=leaf, sha=sha, sha_bytes_sha256=hashlib.sha256(callee).hexdigest(),
                                        tail_sha256=hashlib.sha256(code).hexdigest(), calls=inbound,
                                        code_bytes=len(wrapper), body_sha256=hashlib.sha256(wrapper).hexdigest()))
                    if bodies and app:
                        combined = read(leaf, fd-leaf) + wrapper
                        blob += struct.pack("<QQQQ", leaf % 4096, len(combined), sha-leaf, len(callee))
                        blob += combined + callee
                    continue
                entries.append(dict(name=LEAF, fork=fork, profile=profile, address=leaf, bias=bias,
                                    sha=sha, sha_delta=sha-leaf, sha_bytes_sha256=hashlib.sha256(callee).hexdigest(),
                                    sha_call_bytes=read(call, slot.CALL_BYTES[isa]).hex(), wrapper_bytes=code.hex(),
                                    calls=calls, code_bytes=len(code), body_sha256=hashlib.sha256(code).hexdigest()))
                if bodies and app:
                    blob += struct.pack("<QQQQ", leaf % 4096, len(code), sha-leaf, len(callee)) + code + callee
            if bodies and app:
                label = "merkle-root" if merkle_root else "is-valid-merkle-branch" if merkle else "get-domain" if get_domain else "compute-domain" if domain else "fork-data-root" if fork_data else "sr-hash"
                (directory / f"{label}-{preset}-{profile}.bin").write_bytes(blob)
        for name in (ROOT_FN if merkle_root else MERKLE if merkle else GET_DOMAIN if get_domain else DOMAIN if domain else FORK_DATA if fork_data else LEAF,):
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
    parser.add_argument("--fork-data", action="store_true")
    parser.add_argument("--domain", action="store_true")
    parser.add_argument("--get-domain", action="store_true")
    parser.add_argument("--merkle", action="store_true")
    parser.add_argument("--root", action="store_true")
    args = parser.parse_args()
    records = check_target(args.directory, args.target, args.nm, args.write_bodies, args.all_binaries, args.fork_data, args.domain, args.get_domain, args.merkle, args.root)
    if args.write_bodies and not args.fork_data and not args.domain and not args.get_domain and not args.merkle and not args.root:
        write_certificates(args.directory / "SrHashLinked.lean", args.target.split("-")[1], records)
    for report in records:
        print(json.dumps(report, sort_keys=True))
