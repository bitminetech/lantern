#!/usr/bin/env python3
"""Check the Gloas bid-limit entry, caller and pending leaf in linked executable text."""

import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))

import artifact_common as ac
from check_active_validator_indices_link import bitvecs, executable_mappings, uint8s, words
from check_can_builder_cover_bid_link import CALLEE, DIRECT_CALL_KIND, bind_body, decode_relocation, model_image
from check_get_seed_linked import profiles
from check_pending_builder_balance_linked import FIXED_BYTES
from check_sha256_short_linked import symbol_addresses

FUNCTION = "lantern_get_builder_bid_limit"
VALIDATOR = "lantern_gloas_validate_execution_payload_bid_gossip"
PENDING = "lantern_gloas_get_pending_balance_to_withdraw_for_builder"
TARGETS = sorted(f"{os_name}-{isa}" for isa, oses in ac.OSES.items() for os_name in oses)
# These bytes establish state, address of builder_index, and address of the caller's output word.
POINTER_SETUP = {
    "x86_64": bytes.fromhex("4c89f7498db7a8000000488d942478010000"),
    "arm64": bytes.fromhex("e00318aa61a30291e2e30691"),
    "riscv64": bytes.fromhex("5a8593858c0ab00a"),
}
CALL_BYTES = {"x86_64": 5, "arm64": 4, "riscv64": 8}


# The index and builder count feed the unsigned comparison immediately before this branch.
INDEX_CHECK_INPUTS = {
    ("x86_64", "mainnet"): "498b87a8000000498b9600c52900498b8ef8c429004c01f14839d0",
    ("x86_64", "minimal"): "498b87a8000000498b9680290000498b8e782900004c01f14839d0",
    ("arm64", "mainnet"): "695740f9109f98d23005a0f21c6b70f810a098d23005a0f20a6b70f81c031c8b3f010aeb",
    ("arm64", "minimal"): "695740f91cbf54f90ac354f91c031c8b3f010aeb",
    ("riscv64", "mainnet"): "83b28c0ab7c8290093880850da9803b30800b7c829009388884fda9803bd08005a9d",
    ("riscv64", "minimal"): "83b28c0a8d6893880898da9803b308008d6893888897da9803bd08005a9d",
}
REJECT_CODE = {
    "x86_64": bytes.fromhex("b82d000000"),
    "arm64": bytes.fromhex("a00580d2"),
    "riscv64": bytes.fromhex("1305d002"),
}


def signed(value, bits):
    return (value ^ (1 << (bits - 1))) - (1 << (bits - 1))


def condition_destination(isa, read, pc, status):
    if isa == "x86_64":
        cond = b"\x48\x85\xc0\x0f\x85" if status else b"\x0f\x83"
        op = read(pc, len(cond) + 4)
        ac.require(op.startswith(cond), "unexpected x86-64 bid validator condition")
        return pc + len(op) + int.from_bytes(op[len(cond):], "little", signed=True)
    word, = struct.unpack("<I", read(pc, 4))
    if isa == "arm64":
        opcode = 0xb5000000 if status else 0x54000002
        ac.require(word & 0xff00001f == opcode, "unexpected ARM64 bid validator condition")
        return pc + 4 * signed((word >> 5) & 0x7ffff, 19)
    opcode = 0x00051063 if status else 0x0062f063
    ac.require(word & 0x01fff07f == opcode, "unexpected RV64 bid validator condition")
    immediate = ((word >> 31) << 12 | ((word >> 7) & 1) << 11 |
                 ((word >> 25) & 0x3f) << 5 | ((word >> 8) & 0xf) << 1)
    return pc + signed(immediate, 13)


def check_validator(isa, preset, read, validator, call_site):
    guard_input = bytes.fromhex(INDEX_CHECK_INPUTS[isa, preset])
    before_call = read(validator, call_site - validator)
    guard = before_call.find(guard_input)
    ac.require(guard >= 0 and before_call.rfind(guard_input) == guard,
               "no unique unsigned builder index guard before the bid-limit call")
    guard_pc = validator + guard + len(guard_input)
    reject = condition_destination(isa, read, guard_pc, status=False)
    status_pc = call_site + CALL_BYTES[isa]
    report = condition_destination(isa, read, status_pc, status=True)
    reject_code = REJECT_CODE[isa]
    ac.require(status_pc < reject and reject + len(reject_code) == report and
               read(reject, len(reject_code)) == reject_code,
               "invalid builder indices and helper errors must branch to their status paths")
    return guard_pc, reject, status_pc, report


def offset_for_relocation(isa, site):
    return site + (isa == "x86_64")


def call_target(isa, image, site):
    offset = offset_for_relocation(isa, site)
    if isa == "x86_64":
        ac.require(image[site] == 0xe8, "expected CALL rel32")
    elif isa == "arm64":
        word, = struct.unpack_from("<I", image, site)
        ac.require(word >> 26 == 0b100101, "expected BL imm26")
    else:
        upper, lower = struct.unpack_from("<II", image, site)
        ac.require(upper & 0xfff == 0x097 and lower & 0xfffff == 0x080e7,
                   "expected AUIPC/JALR via ra")
    disp, _, _ = decode_relocation(isa, DIRECT_CALL_KIND[isa], image, offset)
    address = offset + disp
    ac.require(isa != "riscv64" or address % 2 == 0, "unaligned RV64 direct transfer")
    return address


@cache
def archive_member(directory, preset, lx):
    archive = directory / f"liblantern-{preset}{'-lx' if lx else ''}.a"
    member = ac.parse_archive(archive.read_bytes()).get("gloas.o")
    ac.require(member is not None, f"{archive}: missing Gloas member")
    return archive, member


@cache
def archive_site(directory, target, preset, lx):
    os_name, isa = target.split("-", 1)
    archive, member = archive_member(directory, preset, lx)
    obj = ac.parse_object(member, os_name, isa)
    validator = obj.functions[VALIDATOR.replace("_gloas_", "_", 1)]
    helper = obj.functions[FUNCTION]
    low = validator.offset
    high = low + validator.size
    setup = POINTER_SETUP[isa]
    candidates = []
    for site in range(low + len(setup), high - CALL_BYTES[isa]):
        if obj.text[site - len(setup):site] != setup:
            continue
        rel = offset_for_relocation(isa, site)
        targets = [r.target for r in obj.relocations if r.offset == rel and
                   r.kind != "R_RISCV_RELAX"]
        if targets:
            if all(t.removeprefix("_").removeprefix("lx_") == FUNCTION for t in targets):
                candidates.append(site - low)
        elif call_target(isa, obj.text, site) == helper.offset:
            candidates.append(site - low)
    ac.require(len(candidates) == 1, f"{archive}: expected one validator transfer into {FUNCTION}")
    return candidates[0]


def check_helper(isa, os_name, preset, read, base, callee):
    model, relocations = model_image(isa, os_name, preset, FUNCTION)
    actual = read(base, len(model))
    canonical_built = bytearray(actual)
    canonical_model = bytearray(model)
    calls = []
    for offset, name, kind in relocations:
        disp, fixed, width = decode_relocation(isa, kind, actual, offset)
        _, model_fixed, model_width = decode_relocation(isa, kind, model, offset)
        ac.require(width == model_width and fixed == model_fixed,
                   f"{FUNCTION}+{offset:#x}: instruction bits differ")
        if name.startswith(".local+"):
            dest = int(name.removeprefix(".local+"), 16)
            ac.require(0 <= dest < len(model) and offset + disp == dest,
                       f"{FUNCTION}+{offset:#x}: local branch destination differs")
        else:
            ac.require(name == CALLEE and kind == DIRECT_CALL_KIND[isa], f"unexpected call {name}")
            site = offset - (isa == "x86_64")
            ac.require(base + call_target(isa, actual, site) == callee,
                       f"{FUNCTION}+{offset:#x}: pending callee differs")
            calls.append(dict(site=base + site, target=callee,
                              instruction=actual[site:site + CALL_BYTES[isa]].hex()))
        canonical_built[offset:offset + width] = fixed.to_bytes(width, "little")
        canonical_model[offset:offset + width] = model_fixed.to_bytes(width, "little")
    ac.require(canonical_built == canonical_model and len(calls) == 1,
               f"{FUNCTION}: linked body or call count differs")
    return actual, calls[0]


@cache
def state_prefix(directory, preset, lx, nm):
    archive, member = archive_member(directory, preset, lx)
    with TemporaryDirectory(prefix="bid-limit-object-") as temporary:
        obj = Path(temporary) / "gloas.o"
        obj.write_bytes(member)
        output = subprocess.check_output([nm, "--defined-only", str(obj)], text=True)
    fixed = [int(row[0], 16) for line in output.splitlines() if len(row := line.split()) == 3
             and row[1].lower() == "a" and row[2].removeprefix("_") == "BeaconState__fixed"]
    ac.require(fixed == [FIXED_BYTES[preset]], f"{archive}: unexpected complete BeaconState fixed size")
    return fixed[0]


def bind(path, directory, target, preset, prefixes, nm):
    os_name, isa = target.split("-", 1)
    image = path.read_bytes()
    mappings = list(executable_mappings(image, os_name, isa))
    symbols = symbol_addresses(path, nm)

    def symbol(name):
        values = symbols.get(name, set())
        ac.require(len(values) == 1, f"{path}: expected one {name} definition")
        return next(iter(values))

    def file_offset(address, size):
        offsets = [off + address - start for start, length, off in mappings
                   if start <= address and address + size <= start + length]
        ac.require(len(offsets) == 1, f"{path}: unmapped or ambiguous code at {address:#x}+{size:#x}")
        return offsets[0]

    def read(address, size):
        return ac.chunk(image, file_offset(address, size), size)

    records = []
    for prefix in prefixes:
        validator = symbol(prefix + VALIDATOR)
        pending = symbol(prefix + PENDING)
        site_offset = archive_site(directory, target, preset, bool(prefix))
        state_fixed = state_prefix(directory, preset, bool(prefix), nm)
        site = validator + site_offset
        argc = POINTER_SETUP[isa]
        start = site - len(argc)
        setup_and_call = read(start, len(argc) + CALL_BYTES[isa])
        ac.require(setup_and_call.startswith(argc), f"{path}: helper must receive three pointer arguments")
        helper = start + call_target(isa, setup_and_call, len(argc))
        local_entries = symbols.get(FUNCTION, set()) | symbols.get(prefix + FUNCTION, set())
        if local_entries:
            ac.require(helper in local_entries, f"{path}: validator call missed the helper entry")
        guard, reject, status, status_target = check_validator(isa, preset, read, validator, site)
        body, call = check_helper(isa, os_name, preset, read, helper, pending)
        leaf, _ = bind_body(isa, os_name, preset, read, pending, CALLEE, 0)
        tail = 2 if isa == "riscv64" else 0
        code = read(helper, len(body) + tail)
        leaf_code = read(pending, len(leaf) + tail)
        ac.require(pending + len(leaf_code) <= helper or helper + len(code) <= pending,
                   f"{path}: executable footprints overlap")
        if isa != "x86_64":
            ac.require(helper % 4 == 0 and pending % 4 == 0, f"{path}: unaligned linked entries")
        row = dict(namespace=prefix, caller=helper, callee=pending, validator=validator, validator_call=site,
                   validator_index_guard=guard, validator_reject=reject,
                   validator_status_guard=status, validator_status_target=status_target,
                   caller_offset=file_offset(helper, len(code)), callee_offset=file_offset(pending, len(leaf_code)),
                   caller_extent=len(body), callee_extent=len(leaf), caller_fetch_bytes=code.hex(),
                   callee_fetch_bytes=leaf_code.hex(), call=call, state_fixed_bytes=state_fixed)
        if isa == "riscv64":
            low, high = min(helper, pending), max(helper + len(code), pending + len(leaf_code))
            bias = 0 if 0x80000000 <= low < high <= 0x100000000 else 0x80000000
            ac.require(0x80000000 <= low + bias < high + bias <= 0x100000000,
                       f"{path}: signed call chain cannot fit into Sail RAM")
            row.update(sail_bias=bias, sail_caller=helper + bias, sail_callee=pending + bias)
        records.append(row)
    return dict(binary=str(path), target=target, preset=preset, sha256=hashlib.sha256(image).hexdigest(),
                executable_mappings=mappings, bindings=records)



def write_certificate(path, target, products):
    isa = target.split("-", 1)[1]
    model = f"Lantern.{isa.upper()}.{FUNCTION}"
    leaf_isa = f"Lantern.{isa.upper()}" if isa == "riscv64" else f"Lantern.Proofs.{isa.upper()}"
    leaf = f"{leaf_isa}.{CALLEE}"
    lines = [f"import LanternProofs.{isa.upper()}.{FUNCTION}.Equal",
             "set_option maxRecDepth 20000", ""]
    reference = "Lantern.Reference.GetBuilderBidLimit.ABI"
    claims = {}
    for product in products:
        preset = f"Lantern.Models.Preset.{product['preset']}"
        for row in product["bindings"]:
            caller = row["caller"]
            callee = row["callee"]
            text = bytes.fromhex(row["caller_fetch_bytes"])[:row["caller_extent"]]
            pending = bytes.fromhex(row["callee_fetch_bytes"])[:row["callee_extent"]]
            fixed = row["state_fixed_bytes"]
            claims[f"{reference}.fixedStateBytes {preset} = {fixed}"] = "decide +kernel"
            if isa == "x86_64":
                disp = callee - caller - 34
                signed32 = disp % (1 << 32)
                wide = disp % (1 << 64)
                claims[f"({model}.linkedBytes {preset} 0x{wide:x}#64).data.toList = {uint8s(text)}"] = "decide +kernel"
                claims[f"(0x{signed32:x}#32).signExtend 64 = 0x{wide:x}#64"] = "decide +kernel"
                claims[f"0x{caller:x}#64 + 34#64 + 0x{wide:x}#64 = 0x{callee:x}#64"] = "decide +kernel"
                claims[f"({leaf}.presetBytes {preset}).data.toList = {uint8s(pending)}"] = "decide +kernel"
            elif isa == "arm64":
                place = f"0x{caller:x}#64 0x{callee:x}#64"
                claims[f"{model}.linkedWords {preset} {place} = {bitvecs(words(text), 32)}"] = "decide +kernel"
                claims[f"{model}.CallReach (0x{caller:x}#64 + 32#64) 0x{callee:x}#64"] = f"unfold {model}.CallReach; decide +kernel"
                claims[f"({leaf}.presetWords {preset}).toList = {bitvecs(words(pending), 32)}"] = "decide +kernel"
            else:
                raw = bytes.fromhex(row["call"]["instruction"])
                high = int.from_bytes(raw[:4], "little") >> 12
                low = int.from_bytes(raw[4:], "little") >> 20
                place = f"⟨0x{row['sail_caller']:x}#64, 0x{row['sail_callee']:x}#64, 0x{high:x}#20, 0x{low:x}#12⟩"
                claims[f"(List.range {len(text)}).map ({model}.linkedByte {preset} 0x{high:x}#20 0x{low:x}#12) = {bitvecs(text, 8)}"] = "decide +kernel"
                claims[f"(List.range {len(pending)}).map ({leaf}.linkedByte {preset}) = {bitvecs(pending, 8)}"] = "decide +kernel"
                claims[f"{model}.fetchBytes {preset} = {len(text) + 2} ∧ {leaf}.fetchTextBytes {preset} = {len(pending) + 2}"] = "decide +kernel"
                ram = "Lantern.Proofs.RISCV64.SailData.RAMWindow"
                claims[f"{model}.Placement.Valid {place} {preset}"] = (
                    f"unfold {model}.Placement.Valid {model}.Placement.CallReach {ram}; decide +kernel")
    for index, (claim, proof) in enumerate(claims.items()):
        name = f"bid_limit_binding_{index}"
        lines.extend((f"theorem {name} : {claim} := by", f"  {proof}", f"#print axioms {name}"))
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--directory", type=Path)
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--write-entry", type=Path)
    parser.add_argument("--preset", choices=ac.PRESETS)
    parser.add_argument("--lx", action="store_true")
    parser.add_argument("--include-direct", action="store_true")
    parser.add_argument("--certificate", type=Path)
    args = parser.parse_args()
    directory = args.directory or ac.ROOT / "build" / args.target
    try:
        if args.write_entry:
            offset = archive_site(directory, args.target, args.preset, args.lx)
            args.write_entry.write_text(f"#define BID_LIMIT_CALL_OFFSET {offset}\n")
            return
        products = []
        has_lx = args.target != "linux-riscv64"
        for binary, preset, _ in profiles(directory, args.target):
            prefixes = ("", "lx_") if has_lx and binary.name.startswith("lantern-") else ("",)
            products.append(bind(binary, directory, args.target, preset, prefixes, args.nm))
        if args.include_direct:
            extension = ".exe" if args.target.startswith("windows-") else ""
            for preset in ac.PRESETS:
                for suffix in ("", "-lx") if has_lx else ("",):
                    binary = directory / f"get-builder-bid-limit-{preset}{suffix}{extension}"
                    products.append(bind(binary, directory, args.target, preset,
                                         ("lx_" if suffix else "",), args.nm))
        if args.certificate:
            write_certificate(args.certificate, args.target, products)
        for product in products:
            print(json.dumps(product))
    except (ac.ArtifactError, OSError, subprocess.SubprocessError, struct.error) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
