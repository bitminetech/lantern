"""Cases of lantern's light client functions (docs/reference/light-client.md).

The expected values come from the spec modules of consensus-specs v1.7.0-beta.5 (36888ee):
block_to_light_client_header of each fork, run with the forks up to the block's at epoch 0, and upgrade_lc_header_to_capella,
upgrade_lc_header_to_deneb, upgrade_lc_header_to_electra and upgrade_lc_header_to_gloas. The gloas upgrade reads
CAPELLA_FORK_EPOCH and DENEB_FORK_EPOCH: its cases carry the config they ran with.

header_cases(fork, preset, blocks) yields (name, parts) for the blocks of each fork, a map of
fork to a list of (name, SignedBeaconBlock SSZ bytes).
"""

import node  # schedule and run_strict: a spec module under a fork schedule

FORKS = ("phase0", "altair", "bellatrix", "capella", "deneb", "electra", "fulu", "gloas")
PER_FORK = 6  # the blocks of each fork the upgrade cases take


def spec_of(fork, preset):
    return __import__(f"eth_consensus_specs.{fork}.{preset}", fromlist=["*"])


def block_fork(fork, preset, block):
    """The fork of a block of a case of fork: the first from it on whose SignedBeaconBlock its bytes are
    (a multi-fork case holds the blocks of later forks; electra and fulu share the type)."""
    for f in FORKS[FORKS.index(fork):]:
        spec = spec_of(f, preset)
        try:
            if spec.SignedBeaconBlock.decode_bytes(block).encode_bytes() == block:
                return f
        except Exception:  # not of the type
            continue
    raise ValueError(f"a block of a {fork} case is of no fork from {fork} on")


def header_of(fork, preset, block):
    """block_to_light_client_header of the block's fork, altair's before altair: (header fork, header)."""
    spec = spec_of(fork, preset)
    signed = spec.SignedBeaconBlock.decode_bytes(block)
    lc = spec_of("altair", preset) if fork == "phase0" else spec
    hfork = "altair" if fork == "phase0" else fork
    # the forks up to the block's at epoch 0, as a chain whose blocks are of their slot's fork has them
    return hfork, node.run_strict(lc, node.schedule(hfork), lambda: lc.block_to_light_client_header(signed))


def upgrade(preset, frm, header, to, config):
    """The header of fork frm as one of fork to, by the spec's upgrade_lc_header_to_* in turn; the gloas
    upgrade under config."""
    order = FORKS.index
    if order(frm) < order("capella") <= order(to):
        header = spec_of("capella", preset).upgrade_lc_header_to_capella(header)
    if order(frm) < order("deneb") <= order(to):
        header = spec_of("deneb", preset).upgrade_lc_header_to_deneb(header)
    if order(frm) < order("electra") <= order(to):
        header = spec_of("electra", preset).upgrade_lc_header_to_electra(header)
    if order(frm) < order("fulu") <= order(to):  # fulu keeps electra's light client types
        header = spec_of("fulu", preset).LightClientHeader.decode_bytes(header.encode_bytes())
    if order(frm) < order("gloas") <= order(to):  # its argument is an electra.LightClientHeader
        gloas = spec_of("gloas", preset)
        header = spec_of("electra", preset).LightClientHeader.decode_bytes(header.encode_bytes())
        header = node.run_strict(gloas, config, lambda: gloas.upgrade_lc_header_to_gloas(header))
    return header


def with_extra_data(fork, preset, header):
    """The header, of fork capella or later, with an extra_data of MAX_EXTRA_DATA_BYTES bytes."""
    header = spec_of(fork, preset).LightClientHeader.decode_bytes(header.encode_bytes())
    extra = header.execution.extra_data
    header.execution.extra_data = type(extra)(data=b"\xab" * type(extra).LIMIT)
    return header


def header_cases(fork, preset, blocks):
    """lantern_block_to_light_client_header of each block of fork; lantern_upgrade_lc_header of the
    headers of the first PER_FORK blocks of each earlier fork to fork."""
    for name, block in blocks.get(fork, []):
        _, header = header_of(fork, preset, block)
        yield f"header/{name}", {"block": block, "header": header.encode_bytes()}
    if fork == "phase0":
        return
    gloas = FORKS.index(fork) >= FORKS.index("gloas")
    for frm in FORKS[: FORKS.index(fork) + 1]:
        for k, (name, block) in enumerate(blocks.get(frm, [])[:PER_FORK]):
            hfork, header = header_of(frm, preset, block)
            # the header's chain: the forks up to its own at epoch 0
            cases = [(f"upgrade/{frm}/{name}", header, node.schedule(hfork))]
            if gloas and k == 0 and frm != fork:
                # every fork at epoch 0: the upgrade proves block_hash in deneb's payload header
                cases.append((f"upgrade/{frm}/{name}/at_0", header, node.schedule(fork)))
                if FORKS.index(hfork) >= FORKS.index("capella"):
                    cases.append((f"upgrade/{frm}/{name}/extra_data", with_extra_data(hfork, preset, header),
                                  node.schedule(hfork)))
            for cname, h, config in cases:
                out = upgrade(preset, hfork, h, fork, config)
                parts = {"header": h.encode_bytes(), "from": FORKS.index(frm), "out": out.encode_bytes()}
                if gloas:
                    parts["config"] = config
                yield cname, parts
    if gloas:  # the empty header of each layout: the empty header
        for frm in ("altair", "capella", "deneb"):
            header = spec_of(frm, preset).LightClientHeader()
            out = upgrade(preset, frm, header, fork, node.schedule(fork))
            yield f"upgrade/{frm}/empty", {"header": header.encode_bytes(), "from": FORKS.index(frm),
                                           "out": out.encode_bytes(), "config": node.schedule(fork)}
