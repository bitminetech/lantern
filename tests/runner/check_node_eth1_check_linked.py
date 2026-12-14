#!/usr/bin/env python3
"""Bind the Node ETH1_CHECK and its fork dispatch to linked executable bytes."""

import argparse
from functools import cache
import hashlib
import json
import struct
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_active_validator_indices_link import executable_mappings, uint8s
from check_committee_cache_init_linked import validate_dispatch
from check_committee_cache_size_linked import resume_target, riscv_b_displacement, signed
from check_get_seed_linked import function_image, profiles, signed_call
from check_seen_size_linked import archive_object
from check_node_fork_linked import fork_caller_abi
from check_sha256_short_linked import symbol_addresses

FUNCTION = "lantern_node_eth1_check"
CALLER = "lantern_node_run"
LAYOUT = {
    "BeaconState_eth1_deposit_index": "NodeEth1Check.indexOffset",
    "BeaconState_deposit_requests_start_index": "NodeEth1Check.requestsLayoutOffset",
}
COMPARE_BYTES = {"x86_64": 6, "arm64": 8, "riscv64": 6}
CALL_SIZE = {"x86_64": 5, "arm64": 4, "riscv64": 8}
ARGUMENTS = {
    "x86_64": bytes.fromhex("4989c2 4c89ef 488db42480000000"),
    "arm64": bytes.fromhex("ef0300aa e00316aa e1030391"),
    "riscv64": bytes.fromhex("aa8f 5285 8c10"),
}
FORK_ARGUMENTS = {
    "x86_64": bytes.fromhex("498b7d30 488db3d8020000"),
    "arm64": bytes.fromhex("c01a40f9 61620b91"),
    "riscv64": bytes.fromhex("03350a03 9385842d"),
}
PUBLICATION = {
    "x86_64": bytes.fromhex("488b4c2408 488b842480000000 48894178 488b842488000000 48894150 31c0"),
    "arm64": bytes.fromhex("e92b4ca9 293f00f9 2a2b00f9 000080d2"),
    "riscv64": bytes.fromhex("8672 23bc5b06 a672 23b85b04 0145"),
}
CALLER_RETURN = {
    "x86_64": bytes.fromhex("4881c448010000 415f415e415d415c5d5bc3"),
    "arm64": bytes.fromhex("fb7345a9 f96b44a9 f76343a9 f55b42a9 f35341a9 fd7bd9a8 c0035fd6"),
    "riscv64": bytes.fromhex("9270b2745279f279166ab66a566bf66b167cb67c567d19618280"),
}
INVALID_EVENT = {
    "x86_64": bytes.fromhex("b839000000"),
    "arm64": bytes.fromhex("200780d2"),
    "riscv64": bytes.fromhex("13059003"),
}
ARCHIVE_LOAD = {
    "x86_64": bytes.fromhex("4883f82a"),
    "arm64": bytes.fromhex("3fa900f1"),
    "riscv64": bytes.fromhex("1303a002"),
}
MODULE = {"x86_64": "X86_64", "arm64": "ARM64", "riscv64": "RISCV64"}


def check_work_guard(read, isa, selector_args, publication):
    """Check ETH1_CHECK (40), null-state rejection, and the two caller returns."""
    if isa == "x86_64":
        kind = selector_args - 19
        ac.require(read(kind, 6) == bytes.fromhex("4883f8280f85") and
                   read(selector_args - 9, 5) == bytes.fromhex("4d85ed0f84"),
                   "incorrect SysV ETH1 work guards")
        skip = selector_args - 9 + struct.unpack("<i", read(selector_args - 13, 4))[0]
        invalid = selector_args + struct.unpack("<i", read(selector_args - 4, 4))[0]
    else:
        kind = selector_args - 12
        compare, mismatch, null = struct.unpack("<III", read(kind, 12))
        if isa == "arm64":
            ac.require(compare == 0xF100A13F and mismatch & 0xFF00001F == 0x54000001 and
                       null & 0xFF00001F == 0xB4000016, "incorrect AAPCS64 ETH1 work guards")
            skip = selector_args - 8 + 4 * signed((mismatch >> 5) & 0x7FFFF, 19)
            invalid = selector_args - 4 + 4 * signed((null >> 5) & 0x7FFFF, 19)
        else:
            ac.require(compare == 0x02800313 and mismatch & 0x01FFF07F == 0x00629063 and
                       null & 0x01FFF07F == 0x000A0063, "incorrect LP64D ETH1 work guards")
            skip = selector_args - 8 + riscv_b_displacement(mismatch)
            invalid = selector_args - 4 + riscv_b_displacement(null)
    returned = CALLER_RETURN[isa]
    ok = publication + len(PUBLICATION[isa])
    rejected = INVALID_EVENT[isa] + returned
    next_kind = ARCHIVE_LOAD[isa]
    ac.require(skip == ok + len(returned) and read(ok, len(returned + next_kind)) == returned + next_kind,
               "ETH1 success return and non-ETH1 continuation disagree")
    ac.require(read(invalid, len(rejected)) == rejected, "null ETH1 state does not return INVALID_EVENT")
    return kind, skip, invalid


@cache
def caller_image(directory, target, preset, prefix):
    os_name, isa = target.split("-", 1)
    obj = archive_object(directory, preset, prefix, "common", os_name, isa)
    caller = prefix + CALLER
    if caller not in obj.functions:
        address = obj.text_labels.get(caller, obj.text_labels.get("_" + caller))
        ac.require(address is not None, f"{directory}: missing archive {caller}")
        end = min((sym.offset for sym in obj.functions.values() if sym.offset > address),
                  default=len(obj.text))
        obj.functions[caller] = ac.FuncSym(caller, address, end - address, True)
    section = ac.normalize_slice(obj, caller)
    fork_name = "lantern_node_fork"
    fork_symbol = obj.functions.get(prefix + fork_name, obj.functions.get(fork_name))
    fork_delta = fork_symbol.offset - obj.functions[caller].offset
    transfers = sorted((offset, name.removeprefix("_")) for offset, name, _ in section.relocations
                       if name.endswith("_node_eth1_check"))
    expected = [f"{prefix}lantern_{fork}_node_eth1_check" for fork in ac.FORKS]
    ac.require([name for _, name in transfers] == expected,
               f"{target}/{preset}/{prefix}: unexpected or duplicate fork transfers")
    sites = {name: offset for offset, name in transfers}
    first_relocation = min(offset for offset, _, _ in section.relocations)
    return section.bytes[:first_relocation], sites, fork_delta


def layout_checks(directory, target, nm):
    _, isa = target.split("-", 1)
    checks = []
    for preset in ac.PRESETS:
        for profile in ("",) if isa == "riscv64" else ("", "-lx"):
            archive = directory / f"liblantern-{preset}{profile}.a"
            output = subprocess.check_output([nm, "-A", "--defined-only", str(archive)], text=True)
            definitions = {}
            names = set(LAYOUT) | {"BeaconState__fixed"}
            for line in output.splitlines():
                row = line.split()
                if len(row) == 4 and row[2].lower() == "a" and row[3] in names:
                    member = row[0].rstrip(":").rsplit(":", 1)[-1]
                    key = (member, row[3])
                    ac.require(key not in definitions, f"{archive}: duplicate {key}")
                    definitions[key] = int(row[1], 16)
            for fork in ac.FORKS:
                member = f"{fork}.o"
                fixed = definitions[(member, "BeaconState__fixed")]
                checks.append(f"example : NodeEth1Check.fixedBytes .{preset} .{fork} = {fixed} := by decide")
                for name, lean in LAYOUT.items():
                    if name == "BeaconState_eth1_deposit_index" or fork in ("electra", "fulu", "gloas"):
                        value = definitions[(member, name)]
                        argument = f".{preset}" + (f" .{fork}" if name == "BeaconState_deposit_requests_start_index" else "")
                        checks.append(f"example : {lean} {argument} = {value} := by decide")
                    else:
                        ac.require((member, name) not in definitions,
                                   f"{archive}: premature requests-start field in {fork}")
    return checks


def bind(path, target, preset, directory, nm, accelerated):
    os_name, isa = target.split("-", 1)
    data = path.read_bytes()
    mappings = list(executable_mappings(data, os_name, isa))
    symbols = symbol_addresses(path, nm)

    def read(address, length):
        offsets = [address - start + offset for start, size, offset in mappings
                   if start <= address and address + length <= start + size]
        ac.require(len(offsets) == 1, f"{path}: bad executable extent at {address:#x}")
        return ac.chunk(data, offsets[0], length)

    variants = ("", "lx_") if isa != "riscv64" and path.name.startswith("lantern-") else ("",)
    records, claims = [], []
    for prefix in variants:
        anchor, sites, fork_delta = caller_image(directory, target, preset, prefix)
        callees = {}
        for name in sites:
            choices = symbols.get(name, set())
            ac.require(len(choices) == 1, f"{path}: missing or ambiguous {name}")
            callees[name] = next(iter(choices))

        candidates = symbols.get(prefix + CALLER, set()) | symbols.get(CALLER, set())
        if not candidates:
            # Mach-O omits local symbols. Use the non-relocated prologue, then check all
            # signed call destinations to distinguish the scalar and accelerated copies.
            candidates = set()
            for start, size, offset in mappings:
                cursor = data.find(anchor, offset, offset + size)
                while cursor != -1:
                    candidates.add(start + cursor - offset)
                    cursor = data.find(anchor, cursor + 1, offset + size)
        callers = []
        for candidate in candidates:
            if read(candidate, len(anchor)) != anchor:
                continue
            if all(signed_call(isa, read, candidate, site)[0] == callees[name]
                   for name, site in sites.items()):
                callers.append(candidate)
        ac.require(len(callers) == 1, f"{path}: ambiguous or incorrect {prefix}{CALLER} dispatch")
        caller, = callers
        transfers = [
            (caller + site - (isa == "x86_64"), caller + site - (isa == "x86_64") + CALL_SIZE[isa])
            for site in sites.values()
        ]
        validate_dispatch(read, isa, transfers)
        publication = transfers[-1][1]
        for _, resume in transfers[:-1]:
            ac.require(resume_target(read, isa, resume) == publication,
                       f"{path}: successful returns do not converge on the publication")
        prepare = transfers[0][0] - COMPARE_BYTES[isa] - len(ARGUMENTS[isa])
        ac.require(read(prepare, len(ARGUMENTS[isa])) == ARGUMENTS[isa],
                   f"{path}: Node caller supplies different buffer pointers or fork selector")
        _, _, fork_setup, fork_output = fork_caller_abi(isa, read(caller, 32), CALLER)
        selector_resume = prepare - len(fork_output)
        selector_call = selector_resume - CALL_SIZE[isa]
        selector_destination, _, _ = signed_call(isa, read, selector_call, int(isa == "x86_64"))
        selector_targets = symbols.get("lantern_node_fork", set()) | symbols.get(prefix + "lantern_node_fork", set())
        ac.require(selector_destination in (selector_targets or {caller + fork_delta}),
                   f"{path}: wrong Node fork selector")
        selector_setup = FORK_ARGUMENTS[isa] + fork_setup
        selector_args = selector_call - len(selector_setup)
        ac.require(read(selector_args, len(selector_setup)) == selector_setup and
                   read(selector_resume, len(fork_output)) == fork_output,
                   f"{path}: Node caller supplies a different slot, schedule or output")
        ac.require(read(publication, len(PUBLICATION[isa])) == PUBLICATION[isa],
                   f"{path}: Node caller publishes different output words")
        kind, skipped, invalid = check_work_guard(read, isa, selector_args, publication)
        for fork in ac.FORKS:
            name = f"{prefix}lantern_{fork}_node_eth1_check"
            leaf = callees[name]
            expected, relocations = function_image(target, preset, fork, FUNCTION)
            actual = read(leaf, len(expected))
            ac.require(not relocations and actual == expected, f"{path}: {name} body differs")
            site = sites[name]
            destination, displacement, operand = signed_call(isa, read, caller, site)
            record = dict(fork=fork, profile="accelerated" if prefix or accelerated else "scalar",
                          caller=caller, site_offset=site, leaf=leaf, body=actual.hex(),
                          publication=publication, fork_selector=selector_destination,
                          event_kind_check=kind, other_event=skipped, null_state=invalid,
                          call_displacement=displacement, call_operand=operand.hex())
            match = "imageBytes" if isa == "arm64" else "image"
            claims.append(f"example : ({match} .{preset} .{fork}).data.toList = {uint8s(actual)} := by decide")
            placement = leaf
            call_site = caller + site
            packed = int.from_bytes(operand, "little")
            if isa == "x86_64":
                displacement_lean = f"((({packed}#32 : BitVec 32).toInt))"
                call_site += 4
            elif isa == "arm64":
                displacement_lean = f"(4 * ((({packed}#32 : BitVec 32).setWidth 26).toInt))"
            else:
                displacement_lean = (f"(4096 * ((({packed & 0xffffffff}#32 : BitVec 32).extractLsb' 12 20).toInt)"
                                     f" + ((({packed >> 32}#32 : BitVec 32).extractLsb' 20 12).toInt))")
                ac.require((call_site + displacement) % 2 == 0, f"{path}: RV64 call clears a set address bit")
            claims.append(f"example : ({call_site} : Int) + {displacement_lean} = {leaf} := by decide")
            if isa == "riscv64":
                # The executable is linked below the RAM floor. One public uniform bias
                # retains the signed displacements and places the exact fetched bytes in RAM.
                bias = 0 if leaf >= 0x80000000 else 0x80000000
                fetch_size = len(actual) + 2
                tail = read(leaf, fetch_size)[len(actual):]
                ac.require(leaf % 4 == 0 and 0x80000000 <= leaf + bias < leaf + bias + fetch_size <= 0x100000000,
                           f"{path}: cannot place {name} in Sail RAM")
                placement = leaf + bias
                record.update(sail_base=placement, fetch_bytes=fetch_size, tail=tail.hex())
                claims.append(f"example : fetchBytes .{preset} .{fork} = {fetch_size} := by decide")
                claims.append(f"example : ({call_site + bias} : Int) + {displacement_lean} = {placement} := by decide")
            elif isa == "arm64":
                ac.require(leaf % 4 == 0, f"{path}: unaligned {name}")
            elif isa == "x86_64":
                ac.require(0 <= leaf < leaf + len(actual) <= 2**47,
                           f"{path}: noncanonical {name} executable span")
            claims.append(f"example : PlacementWitness .{preset} .{fork} {placement} :="
                          f" nonVacuityAt .{preset} .{fork} {placement} (by decide)")
            records.append(record)
    return dict(binary=str(path), binary_sha256=hashlib.sha256(data).hexdigest(),
                target=target, preset=preset, bindings=records), claims


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="target's freshly linked production and corpus products")
    parser.add_argument("--target", required=True)
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--report", required=True, type=Path)
    parser.add_argument("--lean", type=Path)
    parser.add_argument("--bodies", type=Path, help="emit the verified native leaf images for mapped execution")
    args = parser.parse_args()
    _, isa = args.target.split("-", 1)
    claims = layout_checks(args.directory, args.target, args.nm)
    reports = []
    for path, preset, accelerated in profiles(args.directory, args.target):
        report, checked = bind(path, args.target, preset, args.directory, args.nm, accelerated)
        reports.append(report)
        claims.extend(checked)
    if args.bodies:
        args.bodies.mkdir(parents=True, exist_ok=True)
        for preset in ac.PRESETS:
            for fork in ac.FORKS:
                bodies = {bytes.fromhex(b["body"]) for r in reports if r["preset"] == preset
                          for b in r["bindings"] if b["fork"] == fork}
                ac.require(len(bodies) == 1, f"{args.target}/{preset}/{fork}: variant images disagree")
                body, = bodies
                (args.bodies / f"node-eth1-check-{preset}-{fork}.bin").write_bytes(body)
    args.report.write_text(json.dumps(reports, indent=2) + "\n", encoding="utf-8")
    if args.lean:
        module = MODULE[isa]
        prefix = f"Lantern.Proofs.{module}.{FUNCTION}"
        args.lean.write_text(
            f"import LanternProofs.{module}.{FUNCTION}.Placement\n"
            f"open Lantern.Reference {prefix}\n\n" +
            "\n".join(dict.fromkeys(claims)) + "\n", encoding="utf-8")
    print(f"{args.target}: {sum(len(r['bindings']) for r in reports)} linked ETH1_CHECK entries in {len(reports)} products")


if __name__ == "__main__":
    main()
