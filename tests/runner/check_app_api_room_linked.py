#!/usr/bin/env python3
"""Bind the action reservation and all production calls to executable bytes."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_node_store_slot_linked import decoded_calls
from check_active_validator_indices_link import executable_mappings
from check_get_seed_linked import function_image, signed_call
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses


LEAF = "lantern_app_api_room"
ANCHOR = "lantern_app_main"
FLUSH = "lantern_app_api_flush"


def callers(isa):
    return {"lantern_app_api_action": 3, "lantern_app_api_poll": 5}


TARGETS = tuple(f"{os}-{isa}" for isa, systems in ac.OSES.items() for os in systems)
CALL_SIZE = {"x86_64": 5, "arm64": 4, "riscv64": 8}

# Per call, bind the request, capacity and used loads, scratch arguments,
# status exit, conditional flush and post-flush reservation update.
# Each pair of rows denotes the close and regular scratch areas.
BUFFERS = {
    "x86_64": (
        ("488b83e00a0000 488b08 4883e918 488b5010 48894c2430 4889542438 48897c2440 488d7c2430 488d742448",
         "488b4c2438 483b4c2448 7405",
         "488b83e00a0000 488b4c2448 488b542440 4801ca 48895010 488d440818"),
        ("488b83e00a0000 488b08 4883e918 488b5010 48894c2420 4889542428 48897c2430 488d7c2420 488d742438",
         "488b4c2428 483b4c2438 7405",
         "488b83e00a0000 488b4c2438 488b542430 4801ca 48895010 488d440818"),
    ),
    "arm64": (
        ("697245f9 2a0140f9 4a6100d1 2b0940f9 e04300f9 e0c30191 0a2c00a9 01600091",
         "e93f40f9 ea4740f9 3f010aeb 40000054",
         "697245f9 ea4740f9 eb4340f9 4b010b8b 2b0900f9 20610091 00000a8b"),
        ("697245f9 2a0140f9 4a6100d1 2b0940f9 e03b00f9 e0830191 0a2c00a9 01600091",
         "e93740f9 ea3f40f9 3f010aeb 40000054",
         "697245f9 ea3f40f9 eb3b40f9 4b010b8b 2b0900f9 20610091 00000a8b"),
    ),
    "riscv64": (
        ("8568 938808ae a698 83b20800 03b30200 2113 83b30201 1ae8 1eec 2af0 0808 2c10",
         "6263 a273 63067300", "8568 938808ae a698 83b20800 2273 8273 9a93 23b87200 13858201 1a95"),
        ("8568 938808ae a698 83b20800 03b30200 2113 83b30201 1ae0 1ee4 2ae8 0a85 2c08",
         "2263 e263 63067300", "8568 938808ae a698 83b20800 6263 c263 9a93 23b87200 13858201 1a95"),
    ),
}
# Close, send, refuse and adopt, respectively.
TRANSFERS = {
    "x86_64": (("bf18000000", "4885c0 7540"), ("488b7d30 4883c727 4883e7f8", "4885c0 0f853a010000"),
               ("bf18000000", "4885c0 0f85cf040000"), ("bf20000000", "4885c0 0f85ff030000")),
    "arm64": (("000380d2", "200200b5"), ("891a40f9 209d0091 00f07d92", "a00900b5"),
              ("000380d2", "602000b5"), ("000480d2", "a01b00b5")),
    "riscv64": (("6145", "15ed"), ("6199", "63120514"),
                ("6145", "63130540"), ("13050002", "631e0534")),
}


def model_bytes(target, preset, name):
    code, relocs = function_image(target, preset, None, name)
    ac.require(not relocs, f"{name}: unexpected relocation")
    if target == "linux-riscv64":
        ac.check_riscv_instruction_boundaries(code)
    return code


def resolve(symbols, name, binary):
    found = symbols.get(name, set())
    ac.require(len(found) == 1, f"{binary}: expected one linked {name} symbol")
    return next(iter(found))


def locate(isa, read, caller, extent, name, leaf, needed, flush, preset):
    indices = (2, 3, 0, 0, 0) if name.endswith("_poll") else (0, 1, 0)
    calls = []
    for index in dict.fromkeys(indices):
        inputs, branch, commit = BUFFERS[isa][int(index != 0)]
        fields, status = TRANSFERS[isa][index]
        setup = bytes.fromhex(fields + " " + inputs)
        result = bytes.fromhex(status + " " + branch)
        calls.extend(locate_one(isa, read, caller, extent, name, leaf, flush, setup, result, bytes.fromhex(commit)))
    ac.require(len(calls) == needed, f"{name}: missing reservation")
    calls.sort(key=lambda x: x["site"])
    ac.require(decoded_calls(isa, read(caller, extent), caller, leaf) == [x["site"] - caller for x in calls],
               f"{name}: incomplete reservation coverage")
    return calls


def locate_one(isa, read, caller, extent, name, leaf, flush, setup, result, commit):
    raw = read(caller, extent)
    calls = []
    offset = 0
    while True:
        match = raw.find(setup, offset)
        if match < 0:
            break
        offset = match + len(setup)
        after = offset + CALL_SIZE[isa]
        if raw[after:after + len(result)] != result:
            continue
        site = caller + offset
        resume = site + CALL_SIZE[isa]
        ac.require(resume <= caller + extent, f"{name}: truncated call")
        dest, displacement, _ = signed_call(isa, read, site, int(isa == "x86_64"))
        ac.require(dest == leaf, f"{name} at {site:#x}: branch to {dest:#x}, expected {leaf:#x}")
        actual = read(resume, len(result))
        ac.require(actual == result, f"{name}: unexpected room status or result transfer {actual.hex()}")
        submit = resume + len(result)
        ac.require(submit + CALL_SIZE[isa] + len(commit) <= caller + extent, f"{name}: truncated flush transfer")
        entry, _, _ = signed_call(isa, read, submit, int(isa == "x86_64"))
        ac.require(entry == flush, f"{name}: wrong flush destination {entry:#x}")
        ac.require(read(submit + CALL_SIZE[isa], len(commit)) == commit, f"{name}: wrong reservation update")
        calls.append(dict(caller=name, entry=caller, site=site, resume=resume,
                          flush_site=submit, flush_entry=entry, status_bytes=actual.hex(),
                          call_bytes=read(site, CALL_SIZE[isa]).hex(), displacement=displacement))
    ac.require(calls, f"{name}: missing call to {leaf:#x}")
    return calls


def check_target(directory, target, nm="llvm-nm", bodies=False, function=LEAF):
    os_name, isa = target.split("-", 1)
    profiles = ("",) if isa == "riscv64" else ("", "lx_")
    extension = ".exe" if os_name == "windows" else ""
    reports = []
    for preset in ac.PRESETS:
        app = directory / f"lantern-{preset}{extension}"
        data = app.read_bytes()
        symbols = symbol_addresses(app, nm)
        mappings = list(executable_mappings(data, os_name, isa))
        body = model_bytes(target, preset, function)

        def read(address, size):
            found = [pos + address - base for base, extent, pos in mappings
                     if base <= address and address + size <= base + extent]
            ac.require(len(found) == 1, f"{app}: no unique RX mapping for {address:#x}+{size:#x}")
            return ac.chunk(data, found[0], size)

        entries = []
        for profile in profiles:
            obj = archive_object(directory, preset, profile, "app", os_name, isa)
            anchor = resolve(symbols, profile + ANCHOR, app)
            obj_anchor = obj.text_labels[profile + ANCHOR]

            def linked(name):
                if name == ANCHOR:
                    return anchor
                if isa == "riscv64":
                    return resolve(symbols, name, app)
                return anchor + obj.functions[name].offset - obj_anchor

            leaf = linked(function)
            ac.require(read(leaf, len(body)) == body, f"{app}: linked {profile}{function} differs")
            sites = []
            for name, needed in callers(isa).items():
                # The accelerated anchor is exported as lx_lantern_app_main.
                # On COFF its bytes may be included in the preceding symbol.
                if name == ANCHOR:
                    extent = len(obj.text) - obj_anchor
                else:
                    sym = obj.functions[name]
                    extent = min(sym.size, obj_anchor - sym.offset) if sym.offset < obj_anchor else sym.size
                sites.extend(locate(isa, read, linked(name), extent,
                                    name, leaf, needed, linked(FLUSH), preset))
            first = min(leaf, *(x["site"] for x in sites))
            last = max(leaf + len(body), *(x["resume"] for x in sites))
            bias = 0
            if isa == "x86_64":
                ac.require(0 < first < last < 2**47, f"{app}: noncanonical placement")
            elif isa == "arm64":
                ac.require(leaf % 4 == 0 and all(x["resume"] % 4 == 0 for x in sites),
                           f"{app}: unaligned placement")
            else:
                bias = 0 if leaf >= 0x80000000 else 0x80000000
                ac.require(0x80000000 <= first + bias < last + bias < 0x100000000
                           and leaf % 4 == 0 and all(x["resume"] % 2 == 0 for x in sites),
                           f"{app}: outside the modeled Sail RAM")
            variant = "lx" if profile else "scalar"
            if bodies:
                (directory / f"{function.removeprefix('lantern_').replace('_', '-')}-{preset}-{variant}.bin").write_bytes(body)
            entries.append(dict(profile=variant, address=leaf, anchor=anchor, modeled_bias=bias,
                                body_sha256=hashlib.sha256(body).hexdigest(), calls=sites))
        if function in symbols:
            ac.require({x["address"] for x in entries} == symbols[function], f"{app}: unbound {function} entry")
        reports.append(dict(target=target, binary=app.name, preset=preset, bindings=entries,
                            sha256=hashlib.sha256(data).hexdigest(), executable_mappings=mappings))
    return reports


def main(function=LEAF):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--target", required=True, choices=TARGETS)
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--write-bodies", action="store_true")
    args = parser.parse_args()
    for report in check_target(args.directory, args.target, args.nm, args.write_bodies, function):
        print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
