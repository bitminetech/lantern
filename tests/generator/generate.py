#!/usr/bin/env python3
"""Fetch, check and convert the consensus spec tests into binary case files.

Usage: python tests/generator/generate.py OUT_DIR [FORK | RUNNER ...]

Run it through tests/generator/run.sh, which uses the image from
platform/linux/Dockerfile and the packages in requirements.txt. The file
format is in README.md next to this script. With FORK names, only those forks
are converted; with RUNNER names, only those spec test runners.
"""
import hashlib
import json
import os
import pathlib
import re
import struct
import subprocess
import time
import sys
import tarfile
import urllib.request

import snappy
from ruamel.yaml import YAML
from ssz.container import Container, ProgressiveContainer

import descriptor  # asm-ssz tests/generator/descriptor.py, at the pin in platform/deps.sh
import p2p  # lantern's p2p helper cases, from the pinned spec modules
import reqresp  # lantern's req/resp encoding cases and message types
import engine  # lantern's Engine API client cases
import node  # lantern's node core cases over libp2p
import config  # lantern's network config file cases
import app  # lantern's command line cases
import metrics  # lantern's metrics cases
import light_client  # lantern's light client cases
import http_request  # lantern_http_request cases
import api_route  # lantern_api_route cases, from the beacon-APIs clone
import db  # lantern's database index cases
import eth1  # lantern's eth1 follower cases
import json_codec  # lantern_json_encode cases, from the pinned spec's values

RELEASE = "https://github.com/ethereum/consensus-specs/releases/download/v1.7.0-beta.5/"
ARCHIVES = {  # SHA-256 of each archive of consensus-specs v1.7.0-beta.5 (36888ee)
    "mainnet": "b11803f2fbbf5a01910c06d37e7001f32e8ce9c16d52ee78d2cb60ddfe52d775",
    "minimal": "d27cebe9faf09dc688abd6fd046434b45a13687e3b2c7bae18fe750ac58f3bc5",
}
# The fork choice compliance cases of the release, made by the spec's
# tests/generators/compliance_runners: the minimal preset only.
COMPTESTS = ("comptests.tar.gz", "minimal", "4d569d66cbffb7df413649e192d4b9cc67ad162db2c2c36b7113b8f95193d4c8")
# The forks of lantern's core, in order (include/forks.inc).
FORKS = ("phase0", "altair", "bellatrix", "capella", "deneb", "electra", "fulu", "gloas")
# Spec test runners outside lantern's scope: it has no fast confirmation.
SKIP = {"fast_confirmation"}
# Spec test handlers outside its scope: light_client/sync is the light client's own
# sync (lantern is a beacon node).
SKIP_HANDLERS = {("light_client", "sync")}
# The spec writes the shuffling cases for phase0 only; every later fork keeps
# its functions, so each fork's file holds them.
EVERY_FORK = {("phase0", "shuffling")}
CASE = re.compile(r"tests/(mainnet|minimal)/(\w+)/(\w+)/(\w+)/(\w+)/([^/]+)/([^/]+)$")

MAGIC = b"LANTVEC1"
T_INT, T_BYTES, T_STRING, T_BOOL, T_LIST, T_MAP, T_NULL, T_UINT256, T_NEG_INT = 1, 2, 3, 4, 5, 6, 7, 8, 9


def fail(text):
    sys.exit("generate.py: " + text)


def u64(n):
    return struct.pack("<Q", n)


def blob(data):
    return u64(len(data)) + data


def tlv(value):
    """Encode a YAML value, or SSZ bytes, as a tagged value (README.md)."""
    if value is None:
        return bytes([T_NULL])
    if isinstance(value, bool):
        return bytes([T_BOOL, 1 if value else 0])
    if isinstance(value, int):
        if 0 <= value < 1 << 64:
            return bytes([T_INT]) + u64(value)
        if 0 <= value < 1 << 256:
            return bytes([T_UINT256]) + value.to_bytes(32, "little")
        if -(1 << 63) <= value < 0:
            return bytes([T_NEG_INT]) + struct.pack("<q", value)
        fail(f"integer {value} does not fit in 256 bits")
    if isinstance(value, (bytes, bytearray)):
        return bytes([T_BYTES]) + blob(bytes(value))
    if isinstance(value, str):
        if re.fullmatch(r"0x([0-9a-fA-F]{2})*", value):
            return bytes([T_BYTES]) + blob(bytes.fromhex(value[2:]))
        return bytes([T_STRING]) + blob(value.encode())
    if isinstance(value, (list, tuple)):
        return bytes([T_LIST]) + u64(len(value)) + b"".join(tlv(v) for v in value)
    if isinstance(value, dict):
        out = bytearray([T_MAP]) + u64(len(value))
        for key, v in value.items():
            out += blob(str(key).encode()) + tlv(v)
        return bytes(out)
    fail(f"cannot encode {type(value).__name__}")


def fetch(url, sha256, path):
    """Download url to path once, then check its SHA-256 pin."""
    if not path.exists():
        request = urllib.request.Request(url, headers={"User-Agent": "lantern-vector-generator"})
        with urllib.request.urlopen(request) as response, open(path, "wb") as f:
            while chunk := response.read(1 << 20):
                f.write(chunk)
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while chunk := f.read(1 << 20):
            h.update(chunk)
    if h.hexdigest() != sha256:
        fail(f"{url} has SHA-256 {h.hexdigest()}, expected {sha256}")


def read_cases(archive, forks, runners, lc_forks=()):
    """Yield (fork, runner, handler, suite, case, {file name: bytes}) for the cases of forks in one archive,
    and the sanity blocks cases of lc_forks (the blocks of light_client.header_cases)."""
    current, files = None, {}

    def flush():
        fork, runner = current[0], current[1]
        for target in forks if (fork, runner) in EVERY_FORK else [fork]:
            yield (target, *current[1:], files)

    with tarfile.open(archive, "r:gz") as tar:
        for member in tar:
            m = CASE.search(member.name) if member.isfile() else None
            if not m or m.group(3) in SKIP:
                continue
            lc_blocks = m.group(2) in lc_forks and (m.group(3), m.group(4)) == ("sanity", "blocks")
            if runners and m.group(3) not in runners and not lc_blocks:
                continue
            if m.group(2) not in forks and (m.group(2), m.group(3)) not in EVERY_FORK and not lc_blocks:
                continue
            key = m.groups()[1:6]
            if key != current:
                if current:
                    yield from flush()
                current, files = key, {}
            files[m.group(7)] = tar.extractfile(member).read()
    if current:
        yield from flush()


def case_parts(name, files):
    """The parts of one case: each file, by name without its extension."""
    yaml = YAML(typ="safe")
    parts = {}
    for file, data in sorted(files.items()):
        stem, _, ext = file.partition(".")
        if ext == "ssz_snappy":
            parts[stem] = snappy.uncompress(data)
        elif ext == "yaml":
            parts[stem] = yaml.load(data)
        else:
            fail(f"{name}: file {file} has an unknown kind")
    return parts


class CaseFile:
    """A case file written one case at a time; close() sets the count and gives (count, SHA-256)."""

    def __init__(self, path):
        self.f = open(path, "wb")
        self.f.write(MAGIC + u64(0))
        self.count = 0

    def add(self, name, parts):
        self.f.write(blob(name.encode()) + tlv(parts))
        self.count += 1

    def close(self):
        self.f.seek(len(MAGIC))
        self.f.write(u64(self.count))
        self.f.close()
        h = hashlib.sha256()
        with open(self.f.name, "rb") as f:
            while chunk := f.read(1 << 20):
                h.update(chunk)
        return self.count, h.hexdigest()


def write_file(path, cases):
    out = CaseFile(path)
    for name, parts in cases:
        out.add(name, parts)
    return out.close()


def write_descriptors(path, fork, preset):
    """Every SSZ container type of the fork's spec, with its reference descriptor."""
    spec = __import__(f"eth_consensus_specs.{fork}.{preset}", fromlist=["*"])
    types = {}
    for name in sorted(dir(spec)):
        t = getattr(spec, name)
        if (isinstance(t, type) and issubclass(t, (Container, ProgressiveContainer))
                and t not in (Container, ProgressiveContainer) and t.__name__ == name):
            try:
                types[name] = descriptor.build(t)
            except ValueError:
                continue  # a kind outside asm-ssz's scope, such as a progressive type of a later fork
    for name, t in reqresp.message_types(spec, fork).items():  # the req/resp messages of the spec's text
        types[name] = descriptor.build(t)
    for name, t in reqresp.api_body_types(spec, fork).items():  # lantern's Beacon API request bodies
        types[name] = descriptor.build(t)
    for name, t in reqresp.engine_result_types(spec, fork).items():  # lantern's engine_getPayload results
        types[name] = descriptor.build(t)
    for name, t in reqresp.produce_types(spec, fork).items():  # lantern's block production values
        types[name] = descriptor.build(t)
    for name, t in reqresp.builder_types(spec, fork).items():  # the builder API's containers (builder-specs v0.6.1)
        types[name] = descriptor.build(t)
    for name, t in reqresp.builder_config_types(spec, fork).items():  # lantern's produceBlockV4 body
        types[name] = descriptor.build(t)
    return write_file(path, [(name, {"descriptor": d}) for name, d in types.items()])


def update_ranking_answers(fork, preset, parts):
    """is_better_update of the spec module for each ordered pair (i, j) of a case's updates, at i * count + j."""
    spec = __import__(f"eth_consensus_specs.{fork}.{preset}", fromlist=["*"])
    n = int(parts["meta"]["updates_count"])
    updates = [spec.LightClientUpdate.decode_bytes(parts[f"updates_{i}"]) for i in range(n)]
    return [int(bool(spec.is_better_update(a, b))) for a in updates for b in updates]


def write_kzg_setup(path, preset):
    """The KZG trusted setup of the preset, presets/<preset>/trusted_setups/trusted_setup_4096.json
    of the pinned spec, as one case of three byte strings: the compressed points of each list."""
    spec = pathlib.Path(os.environ["CONSENSUS_SPECS"])
    setup = json.loads((spec / "presets" / preset / "trusted_setups" / "trusted_setup_4096.json").read_text())
    parts = {key: b"".join(bytes.fromhex(p[2:]) for p in setup[key]) for key in ("g1_lagrange", "g1_monomial", "g2_monomial")}
    return write_file(path, [("trusted_setup", parts)])


def write_config(path, preset):
    """The config of the preset, configs/<preset>.yaml of the pinned spec, as one case."""
    spec = pathlib.Path(os.environ["CONSENSUS_SPECS"])
    config = YAML(typ="safe").load((spec / "configs" / f"{preset}.yaml").read_text())
    return write_file(path, [("config", config)])


def main():
    if len(sys.argv) < 2:
        fail("usage: generate.py OUT_DIR [FORK | RUNNER ...]")
    out = pathlib.Path(sys.argv[1])
    names = sys.argv[2:]
    forks = [fork for fork in FORKS if fork in names] or list(FORKS)
    runners = {name for name in names if name not in FORKS}
    sources = out / "sources"
    sources.mkdir(parents=True, exist_ok=True)
    manifest = []
    for preset, sha256 in ARCHIVES.items():
        archives = [(f"{preset}.tar.gz", sha256)]
        if preset == COMPTESTS[1]:
            archives.append((COMPTESTS[0], COMPTESTS[2]))
        for name, digest in archives:
            fetch(RELEASE + name, digest, sources / name)
        for fork in forks:
            file = f"{preset}-{fork}-descriptors.bin"
            count, digest = write_descriptors(out / file, fork, preset)
            manifest.append((file, count, digest))
        kinds = [(kind, module) for kind, module in (("p2p", p2p), ("reqresp", reqresp), ("engine", engine), ("node", node))
                 if not runners or kind in runners]  # each kind of lantern's own cases, when asked for
        if kinds:
            for fork in forks:
                cases = {}
                for kind, module in kinds:
                    for handler, name, parts in module.cases(fork, preset):
                        cases.setdefault(f"{preset}-{fork}-{kind}-{handler}.bin", []).append((name, parts))
                for file, items in sorted(cases.items()):
                    count, digest = write_file(out / file, items)
                    manifest.append((file, count, digest))
                    print(f"{file}: {count} cases")
        if not runners or "json" in runners:
            for fork in forks:
                file = f"{preset}-{fork}-json-encode.bin"
                items = list(json_codec.cases(fork, preset))
                count, digest = write_file(out / file, items)
                manifest.append((file, count, digest))
                print(f"{file}: {count} cases")
                file = f"{preset}-{fork}-json-decode.bin"
                count, digest = write_file(out / file, list(json_codec.decode_cases(fork, preset, items)))
                manifest.append((file, count, digest))
                print(f"{file}: {count} cases")
                engine_items = list(json_codec.engine_decode_cases(fork, preset))
                if engine_items:
                    file = f"{preset}-{fork}-json-engine_decode.bin"
                    count, digest = write_file(out / file, engine_items)
                    manifest.append((file, count, digest))
                    print(f"{file}: {count} cases")
        count, digest = write_config(out / f"{preset}-config.bin", preset)
        manifest.append((f"{preset}-config.bin", count, digest))
        if not runners or "config" in runners:
            file = f"{preset}-phase0-config-parse.bin"
            count, digest = write_file(out / file, list(config.cases(pathlib.Path(os.environ["CONSENSUS_SPECS"]))))
            manifest.append((file, count, digest))
            print(f"{file}: {count} cases")
        if not runners or "app" in runners:
            file = f"{preset}-phase0-app-options.bin"
            count, digest = write_file(out / file, list(app.cases()))
            manifest.append((file, count, digest))
            print(f"{file}: {count} cases")
        if not runners or "metrics" in runners:
            for fork in forks:
                file = f"{preset}-{fork}-metrics-state.bin"
                count, digest = write_file(out / file, list(metrics.state_cases(fork, preset)))
                manifest.append((file, count, digest))
                print(f"{file}: {count} cases")
            file = f"{preset}-phase0-metrics-text.bin"
            count, digest = write_file(out / file, list(metrics.text_cases(os.environ["BEACON_METRICS"])))
            manifest.append((file, count, digest))
            print(f"{file}: {count} cases")
            file = f"{preset}-phase0-metrics-observe.bin"
            count, digest = write_file(out / file, list(metrics.observe_cases()))
            manifest.append((file, count, digest))
            print(f"{file}: {count} cases")
            file = f"{preset}-phase0-metrics-answer.bin"
            count, digest = write_file(out / file, list(metrics.answer_cases(os.environ["BEACON_METRICS"])))
            manifest.append((file, count, digest))
            print(f"{file}: {count} cases")
        if preset == "minimal" and "phase0" in forks and (not runners or "app" in runners):
            # The network directory of the binary's start tests (tests/app/start.sh, start.ps1).
            subprocess.run([sys.executable, str(pathlib.Path(__file__).resolve().parents[1] / "app" / "network.py"),
                            str(out / "network"), preset, "altair", str(int(time.time())), "4096"], check=True)
        if not runners or "api" in runners:
            file = f"{preset}-phase0-http-request.bin"
            count, digest = write_file(out / file, list(http_request.cases()))
            manifest.append((file, count, digest))
            print(f"{file}: {count} cases")
        if not runners or "api" in runners:
            file = f"{preset}-phase0-api-route.bin"
            count, digest = write_file(out / file, list(api_route.cases()))
            manifest.append((file, count, digest))
            print(f"{file}: {count} cases")
        if not runners or "db" in runners:
            file = f"{preset}-phase0-db-index.bin"
            count, digest = write_file(out / file, list(db.cases()))
            manifest.append((file, count, digest))
            print(f"{file}: {count} cases")
            file = f"{preset}-phase0-db-state_diff.bin"
            count, digest = write_file(out / file, list(db.diff_cases()))
            manifest.append((file, count, digest))
            print(f"{file}: {count} cases")
        if "phase0" in forks and (not runners or "eth1" in runners):
            kinds = {}
            for kind, name, parts in eth1.cases(preset):
                kinds.setdefault(kind, []).append((name, parts))
            for kind, items in kinds.items():
                file = f"{preset}-phase0-eth1-{kind}.bin"
                count, digest = write_file(out / file, items)
                manifest.append((file, count, digest))
                print(f"{file}: {count} cases")
        count, digest = write_kzg_setup(out / f"{preset}-kzg_setup.bin", preset)
        manifest.append((f"{preset}-kzg_setup.bin", count, digest))
        files = {}
        on_block = {}  # the fork_choice on_block cases with blobs, for node.blob_cases
        events = {}  # the node-events cases of each fork, from the fork_choice get_head and on_block cases
        reads = {}  # the node-reads cases of each fork, from the same cases
        attrewards = {}  # the node-attrewards cases of each fork, from the rewards cases
        attributes = {}  # the engine-payload_attributes cases of each fork, from operations pre states
        lc_blocks = {}  # the blocks of the sanity and light client cases of each fork, for light_client.header_cases
        want_lc = not runners or "light_client" in runners
        # the upgrade cases take the blocks of every fork up to the last asked for
        lc_forks = FORKS[: max(FORKS.index(fork) for fork in forks) + 1] if want_lc else ()
        for archive, _ in archives:
            for fork, runner, handler, suite, case, data in read_cases(sources / archive, forks, runners, lc_forks):
                name = f"{suite}/{case}"
                if (runner, handler) in (("sanity", "blocks"), ("light_client", "data_collection")) and want_lc:
                    for key in sorted(k for k in data if k.startswith("block")):  # the blocks of lantern's light client cases
                        block = snappy.uncompress(data[key])
                        lc_blocks.setdefault(light_client.block_fork(fork, preset, block), []).append(
                            (f"{runner}/{name}/{key.split('.')[0]}", block))
                if fork not in forks or (runners and runner not in runners):
                    continue  # read for the light client's blocks only
                if (runner, handler) in SKIP_HANDLERS:
                    continue
                file = f"{preset}-{fork}-{runner}-{handler}.bin"
                if file not in files:
                    files[file] = CaseFile(out / file)
                parts = case_parts(name, data)
                if (runner, handler) == ("light_client", "update_ranking"):
                    parts["better"] = update_ranking_answers(fork, preset, parts)
                files[file].add(name, parts)
                if (runner, handler) == ("fork_choice", "on_block") and any(k.startswith("blobs_") for k in parts):
                    on_block.setdefault(fork, []).append((name, parts))
                if runner == "fork_choice" and handler in ("get_head", "on_block") and (not runners or "node" in runners):
                    events.setdefault(fork, []).extend(node.event_cases(fork, preset, [(handler, name, parts)]))
                    reads.setdefault(fork, []).extend(node.read_cases(fork, preset, [(handler, name, parts)]))
                if runner == "rewards" and (not runners or "node" in runners):
                    attrewards.setdefault(fork, []).extend(node.attestation_reward_cases(fork, preset, [(f"{handler}/{name}", parts)]))
                if runner == "transition" and (not runners or "node" in runners):
                    reads.setdefault(fork, []).extend(node.transition_read_cases(fork, preset, [(name, parts)]))
                if runner == "operations" and handler in ("execution_payload", "withdrawals", "parent_execution_payload") and "pre" in parts:
                    attributes.setdefault(fork, []).extend(engine.attribute_cases(fork, preset, [(f"{handler}/{name}", parts)]))
        if not runners or "node" in runners:
            for fork in forks:
                items = [(name, parts) for _, name, parts in node.blob_cases(fork, preset, on_block.get(fork, []))]
                if items:
                    file = f"{preset}-{fork}-node-blobs.bin"
                    count, digest = write_file(out / file, items)
                    manifest.append((file, count, digest))
                    print(f"{file}: {count} cases")
        if not runners or "light_client" in runners:
            for fork in forks:
                items = list(light_client.header_cases(fork, preset, lc_blocks))
                if items:
                    file = f"{preset}-{fork}-lc-header.bin"
                    count, digest = write_file(out / file, items)
                    manifest.append((file, count, digest))
                    print(f"{file}: {count} cases")
        for fork in sorted(attributes):
            items = [(name, parts) for _, name, parts in attributes[fork]]
            if items:
                file = f"{preset}-{fork}-engine-payload_attributes.bin"
                count, digest = write_file(out / file, items)
                manifest.append((file, count, digest))
                print(f"{file}: {count} cases")
        for fork in sorted(attrewards):
            items = [(name, parts) for _, name, parts in attrewards[fork]]
            if items:
                file = f"{preset}-{fork}-node-attrewards.bin"
                count, digest = write_file(out / file, items)
                manifest.append((file, count, digest))
                print(f"{file}: {count} cases")
        for fork in sorted(reads):
            items = [(name, parts) for _, name, parts in reads[fork]]
            if items:
                file = f"{preset}-{fork}-node-reads.bin"
                count, digest = write_file(out / file, items)
                manifest.append((file, count, digest))
                print(f"{file}: {count} cases")
        for fork in sorted(events):
            items = [(name, parts) for _, name, parts in events[fork]]
            if items:
                file = f"{preset}-{fork}-node-events.bin"
                count, digest = write_file(out / file, items)
                manifest.append((file, count, digest))
                print(f"{file}: {count} cases")
        for file in sorted(files):
            count, digest = files[file].close()
            manifest.append((file, count, digest))
            print(f"{file}: {count} cases")
    # With FORK or RUNNER names, the entries of the other files stay.
    path = out / "manifest.txt"
    entries = {}
    if names and path.exists():
        entries = {line.split()[0]: line for line in path.read_text().splitlines() if line}
    entries.update({file: f"{file} {count} {digest}" for file, count, digest in manifest})
    path.write_text("\n".join(entries[file] for file in sorted(entries)) + "\n")
    # A full run leaves only its own case files, so no file of an older layout stays.
    if not names:
        for stale in out.glob("*.bin"):
            if stale.name not in entries:
                stale.unlink()


if __name__ == "__main__":
    main()
