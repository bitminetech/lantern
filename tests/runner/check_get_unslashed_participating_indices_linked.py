#!/usr/bin/env python3
"""Bind the unslashed participation leaf and its six incoming calls per fork."""
import argparse
from functools import cache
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

from check_sha256_at_linked import patch_local

COUNT = "lantern_get_unslashed_participating_indices"
FORKS = ("altair", "bellatrix", "capella", "deneb", "electra", "fulu", "gloas")

CALLERS = ("get_flag_index_deltas", "get_inactivity_penalty_deltas", "node_reward_totals")


# Order is flag deltas, inactivity deltas, then the four reward totals calls.
# All five arguments are pointers. Include scratch restoration for reward totals.
SETUP = {
    "x86_64": ["4889df4889ee488d5424204c89e14c8b0424", "4889df488d742428488d5424204c89e14c8b0424"]
              + ["4889df488d742428498d55004c89e14c8b442408"] * 3 + ["4889df488d742428488d5424204c89e14c8b442408"],
    "arm64": ["e90315aae00313aae10314aae2830191e30309aae40319aa",
              "e30315aa290080d2e93700f9e00313aae1a30191e2830191e40319aa"]
             + ["e00313aae1a30191e20316aae30315aae4031aaa"] * 3 + ["e00313aae1a30191e2030aaae30315aae4031aaa"],
    "riscv64": ["2685ca850a86ce865e87", "26852c000a86ce865e87"]
               + ["26852c005286ce866287"] * 3 + ["26852c007286ce866287"],
}
RESUME = {
    "x86_64": [["4885c00f85ed010000", "4885c00f85d3000000",
                "488b0c2449890c244885c00f8503020000", "488b0c2449890c244885c00f85a5010000",
                "488b0c2449890c244885c00f8547010000", "488b0c2449890c244885c00f85db000000"]] * 2,
    "arm64": [["a00e00b5", "600700b5", "b90200f9a01000b5", "b90200f9200e00b5", "b90200f9a00b00b5", "b90200f9800800b5"],
              ["200e00b5", "600600b5", "b90200f9c00f00b5", "b90200f9400d00b5", "b90200f9c00a00b5", "b90200f9a00700b5"]],
    "riscv64": [["631f0516", "79e5", "23b079016310051c", "23b07901631f0516", "23b07901631e0512", "23b0790175e5"],
                ["631d0516", "79e1", "23b07901631c051a", "23b07901631b0516", "23b07901631a0512", "23b0790175e1"]],
}


@cache
def linked_body(target, preset, member, name):
    raw, relocs = function_image(target, preset, member, name)
    code = bytearray(raw)
    for off, label, kind in relocs:
        ac.require(target == "linux-riscv64" and label.startswith(".local+"), "nonlocal relocation")
        to = int(label.split("+")[1], 0)
        ac.require(to % 4 == 0 and 0 <= to < len(raw), "invalid transfer")
        if kind == "R_RISCV_BRANCH":
            patch_local(code, off, kind, to)
        else:
            ac.require(kind == "R_RISCV_JAL" and code[off:off+4].hex() == "6f000000", "expected JAL x0")
            d = (to-off) & 0x1fffff
            word = 0x6f | ((d >> 20) << 31) | ((d >> 1) & 1023) << 21 | ((d >> 11) & 1) << 20 | (d & 0xff000)
            code[off:off+4] = word.to_bytes(4, "little")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return bytes(code)


def transfer(isa, name, start, text, leaf, read, off, index, preset, role):
    site = start + off
    resume = site + slot.CALL_BYTES[isa]
    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
    ac.require(dest == leaf and resume + 4 <= start + len(text), f"{name}: incorrect transfer")
    if isa == "riscv64":
        ac.require((site + disp) % 2 == 0, "odd JALR address")
    position = CALLERS.index(role) + index
    before = bytes.fromhex(SETUP[isa][position])
    after = bytes.fromhex(RESUME[isa][preset == "minimal"][position])
    ac.require(off >= len(before) and text[off-len(before):off] == before, f"{name}: argument setup")
    ac.require(resume + len(after) <= start + len(text) and read(resume, len(after)) == after,
               f"{name}: scratch restoration or status branch")
    return dict(caller=name, entry=start, site=site, resume=resume,
                displacement=disp, operand=operand.hex(), target=dest,
                caller_sha256=hashlib.sha256(text).hexdigest())


def check_target(directory, target, nm="llvm-nm", bodies=False, all_binaries=False):
    os_name, isa = target.split("-")
    reports = []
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
            for member in FORKS:
                obj = archive_object(directory, preset, "", member, os_name, isa)
                leaf = named(prefix + f"lantern_{member}_get_unslashed_participating_indices")
                sites = []
                for role in CALLERS:
                    caller = f"lantern_{member}_{role}"
                    at = named(prefix + caller)
                    text = read(at, obj.functions[caller].size)
                    offsets = sorted(slot.decoded_calls(isa, text, at, leaf))
                    ac.require(len(offsets) == (4 if role == "node_reward_totals" else 1),
                               f"{path}: wrong call count in {caller}")
                    for index, off in enumerate(offsets):
                        sites.append(transfer(isa, caller, at, text, leaf, read, off, index, preset, role))
                name = COUNT
                profile = "lx" if prefix or accelerated else "scalar"
                body = linked_body(target, preset, member, name)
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
                    stem = "get-unslashed-participating-indices"
                    (directory / f"{stem}-{preset}-{member}-{profile}.bin").write_bytes(body)
                entries.append(dict(name=name, fork=member, profile=profile, address=leaf, bias=bias, calls=sites,
                                    body_sha256=hashlib.sha256(body).hexdigest()))
        if COUNT in syms:
            ac.require({x["address"] for x in entries} == syms[COUNT], f"{path}: unbound {COUNT}")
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
