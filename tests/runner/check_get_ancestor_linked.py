#!/usr/bin/env python3
"""Check both get_ancestor ABIs against the mapped wrapper and its ancestor walk."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
import check_node_store_slot_linked as slot
from check_ancestor_linked import LEAF, image, WRAPPER
from check_balance_churn_linked import root_image
from check_get_seed_linked import function_image, profiles, signed_call
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader
from check_sha256_short_linked import symbol_addresses

ROOT = "lantern_get_ancestor"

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
            profile = "lx" if prefix or accelerated else "scalar"
            for level, fork in enumerate(ac.FORKS):
                calls = []
                body = image(target, preset, fork, LEAF)
                caller = f"{prefix}lantern_{fork}_get_ancestor"
                start = named(caller)
                before, after = map(bytes.fromhex, WRAPPER[isa][level == 7])
                ac.require(read(start, len(before)) == before, f"{path}: {caller} argument setup")
                site = start + len(before)
                resume = site + slot.CALL_BYTES[isa]
                leaf, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                ac.require(read(resume, len(after)) == after, f"{path}: {caller} output reload")
                ac.require(isa != "riscv64" or (site + disp) % 2 == 0, "odd JALR address")
                calls.append(dict(caller=caller, entry=start, site=site, resume=resume,
                                  displacement=disp, operand=operand.hex()))
                ac.require(read(leaf, len(body)) == body, f"{path}: {prefix}{fork} bytes differ")
                bias = 0
                if isa == "riscv64":
                    bias = 0 if leaf >= 0x80000000 else 0x80000000
                    ac.require(leaf % 4 == 0 and 0x80000000 <= leaf + bias <= 0x100000000 - len(body),
                               f"{path}: placement outside Sail RAM")
                if isa == "arm64":
                    ac.require(leaf % 4 == 0, f"{path}: unaligned code")
                if isa == "x86_64":
                    ac.require(0 < leaf < 2**47 - len(body), f"{path}: noncanonical entry")
                raw_root, relocs = function_image(target, preset, fork, ROOT)
                linked, transfers = root_image(isa, raw_root, relocs, start, leaf, LEAF)
                ac.require(read(start, len(linked)) == linked and len(transfers) == 1 and
                           transfers[0]["site"] == site + int(isa == "x86_64") and
                           transfers[0]["displacement"] == disp, f"{path}: wrapper binding mismatch")
                pad = 2 if isa == "riscv64" else 0
                read(start, len(linked) + pad)
                read(leaf, len(body) + pad)
                ac.require(start + len(linked) + pad <= leaf or leaf + len(body) + pad <= start,
                           f"{path}: overlapping code")
                if isa == "riscv64":
                    ac.require(start % 4 == 0 and 0x80000000 <= start+bias and
                               max(start+len(linked), leaf+len(body))+bias+pad <= 0x100000000,
                               f"{path}: invalid wrapper mapping")
                elif isa == "arm64":
                    ac.require(start % 4 == 0, f"{path}: unaligned wrapper")
                else:
                    ac.require(0 < start < 2**47 - len(linked), f"{path}: noncanonical wrapper")
                calls[0].update(callee=LEAF, target=leaf, callee_sha256=hashlib.sha256(body).hexdigest())
                if bodies and app:
                    # Keep the mapped instructions and redirect the single signed call
                    # to the same verified walk, placed on a local 16-byte boundary.
                    off = (len(linked) + pad + 15) & ~15
                    test, _ = root_image(isa, raw_root, relocs, 0, off, LEAF)
                    target_pc, _, _ = signed_call(isa, lambda i,n: test[i:i+n], len(before),
                                                    int(isa == "x86_64"))
                    ac.require(target_pc == off, "test call missed its mapped callee")
                    (directory / f"get-ancestor-{preset}-{profile}-{level}.bin").write_bytes(
                        test.ljust(off, bytes(1)) + body)
                entries.append(dict(name=ROOT, fork=fork, profile=profile, address=start, bias=bias,
                                    calls=calls, body_sha256=hashlib.sha256(linked).hexdigest()))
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
