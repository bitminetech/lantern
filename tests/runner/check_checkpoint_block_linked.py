#!/usr/bin/env python3
"""Trace the public on_block call into the epoch check and the ancestor walk."""
import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
import check_node_store_slot_linked as slot
from check_seen_size_linked import archive_object
from check_ancestor_linked import LEAF, image
from check_balance_churn_linked import root_image
from check_get_seed_linked import function_image, profiles, signed_call
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader
from check_sha256_short_linked import symbol_addresses

ROOT = "lantern_checkpoint_block"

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
            for level, fork in enumerate(ac.FORKS):
                calls = []
                body = image(target, preset, fork, LEAF)
                caller = f"{prefix}lantern_{fork}_on_block"
                public = named(caller)
                obj = get_object(directory, preset, "", fork, os_name, isa)
                anchor = obj.functions[f"lantern_{fork}_on_block"]
                if isa == "riscv64":
                    # RV relaxation changes the distance between symbols.
                    owners = sorted(named(f"lantern_{f}_on_block") for f in ac.FORKS)
                    sites = sorted(syms[ROOT])
                    ac.require(len(sites) == len(owners), f"{path}: wrong checkpoint multiplicity")
                    start = sites[owners.index(public)]
                else:
                    start = public + obj.functions[ROOT].offset - anchor.offset
                offsets = slot.decoded_calls(isa, read(public, anchor.size), public, start)
                ac.require(len(offsets) == 1, f"{path}: wrong {caller} checkpoint calls {offsets}")
                outer = offsets[0] + int(isa == "x86_64")
                dest, outer_disp, _ = signed_call(isa, read, public, outer)
                ac.require(dest == start, f"{path}: wrong checkpoint destination")
                ac.require(isa != "riscv64" or (public + outer + outer_disp) % 2 == 0,
                           f"{path}: odd JALR target")
                raw_root, relocs = function_image(target, preset, fork, ROOT)
                offset, = [off for off, name, _ in relocs if name == LEAF]
                site = start + offset - int(isa == "x86_64")
                resume = site + slot.CALL_BYTES[isa]
                leaf, disp, operand = signed_call(isa, read, start, offset)
                ac.require(isa != "riscv64" or (site + disp) % 2 == 0, "odd JALR address")
                calls.append(dict(caller=ROOT, entry=start, site=site, resume=resume,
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
                    target_pc, _, _ = signed_call(isa, lambda i,n: test[i:i+n], 0, offset)
                    ac.require(target_pc == off, "test call missed its mapped callee")
                    (directory / f"checkpoint-block-{preset}-{profile}-{level}.bin").write_bytes(
                        test.ljust(off, bytes(1)) + body)
                entries.append(dict(name=ROOT, fork=fork, profile=profile, address=start, bias=bias,
                                    via=caller, public=public, outer=outer, calls=calls,
                                    body_sha256=hashlib.sha256(linked).hexdigest()))
        known = syms.get(ROOT, set()) | syms.get("lx_" + ROOT, set())
        if known:
            ac.require(known == {x["address"] for x in entries}, f"{path}: unbound {ROOT}")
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
