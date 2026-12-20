#!/usr/bin/env python3
"""Check the Gloas boost decision and the inputs, outputs and status branches in both callers."""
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
from check_committee_fraction_linked import adapter
from check_attestation_score_linked import query_setup, status_check

ROOT = "lantern_boost_applies"
CALLERS = ("lantern_weight", "lantern_weights")


@cache
def image(target, preset, symbol=ROOT):
    raw, relocs = function_image(target, preset, "gloas", symbol)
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


def check_adapter(isa, preset, caller, text, start, leaf, fraction, score, read, off):
    many = caller == "lantern_weights"
    # The first word of the query is the result of the checked fraction.
    # Save the parent before computing its score. In the multiple-weight
    # pass the score is already in the pending column of the weight table.
    save, setup, reload = {
        "x86_64": (
            ("",
             "488d542420488b742430488d4c24384889df", "488b5424384885d2"),
            ("4889742438486bd218498b14174889542430",
             "488d542428488b742438488d4c24404889df", "488b5424404885d2")),
        "arm64": (
            ("",
             "e2830191e13b40f9e3e30191e00313aa", "e13f40f9"),
            ("eb3f00f9090380d2497f099be26a69f8e23b00f9",
             "e2a30191e13f40f9e3030291e00313aa", "e14340f9")),
        "riscv64": (
            ("", "0a86c26534082685", "e265"),
            ("1eec614333036c0256930336030032e8", "3000e26514102685", "8275")),
    }[isa][many]
    save, setup, reload = map(bytes.fromhex, (save, setup, reload))
    size = slot.CALL_BYTES[isa]

    def check_call(i, dest):
        actual, disp, operand = signed_call(isa, read, start+i, int(isa == "x86_64"))
        ac.require(actual == dest and (isa != "riscv64" or (start+i+disp) % 2 == 0),
                   f"{caller}: wrong transfer at {start+i:#x}")
        return disp, operand

    disp, operand = check_call(off, leaf)
    ac.require(text[off-len(setup):off] == setup, f"{caller}: boost setup")
    after = text[off+size:]
    if isa == "x86_64":
        status = "4885c0740a4889442420e9" if many else "4885c00f85"
        gap = 15 if many else 9
    elif isa == "arm64":
        status = "600000b4e03300f9" if many else "a00400b5"
        gap = 12 if many else 4
    else:
        status = "19c12ae0" if many else "25e9"
        gap = 6 if many else 2
    ac.require(after.startswith(bytes.fromhex(status)) and after[gap:].startswith(reload),
               f"{caller}: boost status or result load")
    i = off - len(setup) - gap - size
    check_call(i, fraction)
    offset, before = adapter(isa, caller, 520, text[i+size:])
    j = i - len(before)
    ac.require(text[j:i] == before, f"{caller}: threshold input")
    if not many:
        # The pending score is written straight to the boost input.
        tail = {"x86_64": 9, "arm64": 4, "riscv64": 2}[isa]
        j -= tail + size
        check_call(j, score)
        status_check(isa, "weak", text[j+size:])
        save, out = query_setup(isa, preset, "gloas", "weak")
        ac.require(out == offset+8, f"{caller}: pending score slot")
    ac.require(j >= len(save) and text[j-len(save):j] == save, f"{caller}: saved parent and score")
    return dict(caller=caller, entry=start, site=start+off, resume=start+off+size,
                displacement=disp, operand=operand.hex(), query_offset=offset, output_offset=offset+24)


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
            member = "gloas"
            obj = get_object(directory, preset, "", member, os_name, isa)

            def address(name):
                if isa != "riscv64":
                    anchor = "lantern_gloas_node_import"
                    return anchors[member] + obj.functions[name].offset - obj.functions[anchor].offset
                if name == ROOT:
                    return named(name)
                values = sorted(syms[name])
                ac.require(len(values) == len(forks), f"{path}: {name} multiplicity")
                return values[sorted(anchors.values()).index(anchors[member])]

            name = ROOT
            leaf = address(name)
            sites = []
            for caller in CALLERS:
                start = address(caller)
                text = read(start, obj.functions[caller].size)
                positions = slot.decoded_calls(isa, text, start, leaf)
                ac.require(len(positions) == 1, f"{path}: wrong {caller} sites {positions}")
                sites.append(check_adapter(isa, preset, caller, text, start, leaf, address("lantern_committee_fraction"),
                                           address("lantern_attestation_score"), read, positions[0]))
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
