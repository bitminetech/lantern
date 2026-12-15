#!/usr/bin/env python3
"""Bind the circular peer search to linked callers and both core profiles."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac
from check_sha256_at_linked import patch_local
import check_node_store_slot_linked as slot
from check_get_seed_linked import function_image, profiles, signed_call
from check_active_validator_indices_link import executable_mappings
from check_metrics_observe_linked import mapped_reader
from check_seen_size_linked import archive_object
from check_sha256_short_linked import symbol_addresses

LEAF = "lantern_node_next_peer"
CALLS = {"lantern_node_sidecar_retry": (LEAF,),
         "lantern_node_envelope_fetch": (LEAF,), "lantern_node_sync": (LEAF, LEAF)}
BRANCHES = [(4, 108), (44, 84), (56, 84), (68, 84), (80, 112),
            (88, 108), (96, 24), (104, 24)]


def image(target, preset, name):
    code, relocs = function_image(target, preset, None, name)
    if target != "linux-riscv64":
        ac.require(not relocs, f"{name}: unexpected relocation")
        return code
    ac.require(relocs == [(off, f".local+{to:#x}", "R_RISCV_BRANCH") for off, to in BRANCHES],
               f"{name}: unexpected local branches")
    code = bytearray(code)
    for off, to in BRANCHES:
        patch_local(code, off, "R_RISCV_BRANCH", to)
    ac.check_riscv_instruction_boundaries(code)
    return bytes(code)


def wrapper(isa, caller):
    """Bind the complete query, table resolution, result reload and hit address."""
    i = list(CALLS).index(caller)
    sync = i == 2
    if isa == "x86_64":
        frame = "53554154415541564157" + ("4881ecd8000000" if sync else "4883ec78")
        sources = ("488bbb78170000488b342431d24883f8060f93c2", "488bbb38180000488b74241031d2",
                   "488bbb60170000488b74240831d248837c2448060f93c2", "488bbb6817000031f631d2")
        args = "4889bc24980000004889b424b0000000" if sync else "48897c24384889742450"
        bound = ("4889742458", "48c7442458ffffffff", "4889b424b8000000", "48c78424b8000000ffffffff")
        setup = "488d0c9501000000" + ("48898c24a0000000" if sync else "48894c2440")
        setup += "488b8bf0000000" + ("48898c24a8000000" if sync else "48894c2448")
        setup += "488b8b80000000488b7b784801df"
        setup += ("48898c24900000004889bc24c8000000488db42490000000488d9424c0000000" if sync else
                  "48894c243048897c2468488d742430488d542460")
        after = ("488b8424c00000004883f8ff0f84" if sync else "488b4424604883f8ff74")
        gap = 4 if sync else 1
        entry = "4869d0f0000000" + ("48039424c8000000" if sync else "4803542468")
        out = 192 if sync else 96
    elif isa == "arm64":
        frame = ("fd7baea9" if sync else "fd7bb4a9") + "fd030091"
        sources = ("60be4bf9e10319aa7f1b00f1e2379f9a", "601e4cf9e1031baa020080d2",
                   "60b24bf9e1031baae24740f95f1800f1e2379f9a", "60b64bf9010080d2020080d2")
        args = "e06f00f9e17b00f9" if sync else "e03f00f9e14b00f9"
        bound = ("e14f00f9", "09008092e94f00f9", "e17f00f9", "09008092e97f00f9")
        setup = "290080d22909028b6a7a40f9" + ("e92b0ea9" if sync else "e92b08a9")
        setup += "603e40f9694240f96002008b"
        setup += ("e96b00f9e08700f9e1430391e2030491" if sync else "e93b00f9e05700f9e1c30191e2830291")
        after = ("e08340f9" if sync else "e05340f9") + "1f0400b1"
        gap = 4
        entry = ("e18740f9" if sync else "e15740f9") + "091e80d20104099b"
        out = 256 if sync else 160
    else:
        frame = "2d7186e1" if sync else "317186f0"
        sources = ("856893888877a69803b50800de85994233b65c0013461600", "896893888883a69803b50800e6850146",
                   "856893880876a69803b50800e285227399433336730013461600", "856893888876a69803b5080081450146")
        args = "aafc2ee9" if sync else "2aec2ef8"
        bound = ("2efc", "fd5216fc", "2eed", "fd5216ed")
        setup = "931226008502" + ("16e183b2040f16e5" if sync else "16f083b2040f16f4")
        setup += "83b20408a87c2695" + ("96f82af58c181011" if sync else "16e8aae40c089000")
        after = ("0a75" if sync else "0665") + "fd52"
        gap = 4
        entry = ("aa75" if sync else "a665") + "9302000fb382a2029695"
        out = 160 if sync else 64
    setups = [bytes.fromhex(sources[j] + args + bound[j] + setup) for j in range(i, i + len(CALLS[caller]))]
    return bytes.fromhex(frame), out, setups, bytes.fromhex(after), gap, bytes.fromhex(entry)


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
            obj = archive_object(directory, preset, prefix, "common", os_name, isa)
            anchor = prefix + slot.ANCHOR
            base = named(anchor) - obj.text_labels[anchor]

            def entry(name):
                if isa == "riscv64":
                    return named(name)
                return base + obj.functions[name].offset

            leaves = {name: entry(name) for name in (LEAF,)}
            verified = {name: [] for name in leaves}
            for caller, expected in CALLS.items():
                symbol = obj.functions[caller]
                start = entry(caller)
                frame, out, setups, after, gap, compute = wrapper(isa, caller)
                text = read(start, symbol.size)
                ac.require(text.startswith(frame), f"{path}: {caller} frame changed")
                sites = [off for setup in setups for off in slot.locate(text, setup, 1)]
                ac.require(len(sites) == len(expected), f"{path}: {caller} setups at {sites}, output {out}")
                for name, leaf in leaves.items():
                    actual = slot.decoded_calls(isa, text, start, leaf)
                    ac.require(actual == [s for s, fn in zip(sites, expected) if fn == name],
                               f"{path}: {caller} unexpected transfers to {name}")
                for off, name in zip(sites, expected):
                    site = start + off
                    resume = site + slot.CALL_BYTES[isa]
                    dest, disp, operand = signed_call(isa, read, site, int(isa == "x86_64"))
                    ac.require(dest == leaves[name] and read(resume, len(after)) == after,
                               f"{path}: {caller} wrong destination or output reload")
                    branch = resume + len(after)
                    insn = int.from_bytes(read(branch, gap), "little")
                    if isa == "arm64":
                        ac.require(insn & 0xff00001f == 0x54000000, "expected b.eq on missing index")
                    if isa == "riscv64":
                        ac.require(insn & 0x01fff07f == 0x00550063, "expected beq on missing index")
                    ac.require(read(branch + gap, len(compute)) == compute, "wrong peer entry address")
                    ac.require(isa != "riscv64" or (site + disp) % 2 == 0, "odd JALR address")
                    verified[name].append(dict(caller=caller, entry=start, site=site, resume=resume,
                                               displacement=disp, operand=operand.hex(), output_offset=out))
            profile = "lx" if prefix or accelerated else "scalar"
            for name, leaf in leaves.items():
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
                entries.append(dict(name=name, profile=profile, address=leaf, bias=bias, calls=verified[name],
                                    body_sha256=hashlib.sha256(body).hexdigest()))
        for name in (LEAF,):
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
