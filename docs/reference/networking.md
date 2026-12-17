# Networking rules

Gossip rules, subnets, custody, topics.

## Contents

### Functions

- [`lantern_get_custody_groups`](#function-lantern_get_custody_groups): the custody groups of a node.
- [`lantern_compute_columns_for_custody_group`](#function-lantern_compute_columns_for_custody_group): the columns of a custody group.
- [`lantern_compute_subnet_for_data_column_sidecar`](#function-lantern_compute_subnet_for_data_column_sidecar): the subnet of a column.
- [`lantern_verify_data_column_sidecar_inclusion_proof`](#function-lantern_verify_data_column_sidecar_inclusion_proof): checks that a sidecar's commitments are in its block.
- [`lantern_verify_partial_data_column_header_inclusion_proof`](#function-lantern_verify_partial_data_column_header_inclusion_proof): the same check for a partial column header.
- [`lantern_verify_partial_data_column_sidecar_kzg_proofs`](#function-lantern_verify_partial_data_column_sidecar_kzg_proofs): checks the cells of a partial column.
- [`lantern_compute_subnet_for_blob_sidecar`](#function-lantern_compute_subnet_for_blob_sidecar): the subnet of a blob sidecar.
- [`lantern_verify_blob_sidecar_inclusion_proof`](#function-lantern_verify_blob_sidecar_inclusion_proof): checks that a blob sidecar's commitment is in its block.
- [`lantern_compute_fork_version`](#function-lantern_compute_fork_version): the fork version at an epoch.
- [`lantern_compute_fork_digest`](#function-lantern_compute_fork_digest): the fork digest at an epoch.
- [`lantern_compute_attestation_subnet_prefix_bits`](#function-lantern_compute_attestation_subnet_prefix_bits): the node ID bits that pick a subnet.
- [`lantern_compute_min_epochs_for_block_requests`](#function-lantern_compute_min_epochs_for_block_requests): the epochs of blocks a node serves.
- [`lantern_max_compressed_len`](#function-lantern_max_compressed_len): the longest Snappy output of n bytes.
- [`lantern_max_message_size`](#function-lantern_max_message_size): the largest gossip RPC message.
- [`lantern_compute_subscribed_subnet`](#function-lantern_compute_subscribed_subnet): one attestation subnet of a node.
- [`lantern_compute_subscribed_subnets`](#function-lantern_compute_subscribed_subnets): the attestation subnets of a node.
- [`lantern_compute_max_request_blob_sidecars`](#function-lantern_compute_max_request_blob_sidecars): the most blob sidecars of one request.
- [`lantern_compute_max_request_data_column_sidecars`](#function-lantern_compute_max_request_data_column_sidecars): the most column sidecars of one request.
- [`lantern_compute_max_data_column_sidecar_size`](#function-lantern_compute_max_data_column_sidecar_size): the most SSZ bytes of a gloas DataColumnSidecar.
- [`lantern_compute_enr_fork_id`](#function-lantern_compute_enr_fork_id): the value of the ENR `eth2` key.
- [`lantern_compute_next_fork_digest`](#function-lantern_compute_next_fork_digest): the value of the ENR `nfd` key.
- [`lantern_gossip_topic`](#function-lantern_gossip_topic): the topic string of a gossip topic.
- [`lantern_gossip_topic_parse`](#function-lantern_gossip_topic_parse): the gossip topic of a topic string.
- [`lantern_compute_message_id`](#function-lantern_compute_message_id): the message-id of a gossip message.
- [`lantern_seen_size`](#function-lantern_seen_size): the buffer size of a `Seen` with given capacities.
- [`lantern_seen_init`](#function-lantern_seen_init): an empty `Seen`.
- [`lantern_seen_copy`](#function-lantern_seen_copy): copies a `Seen` into a buffer with more capacity.
- [`lantern_seen_add_block`](#function-lantern_seen_add_block): records a block that is known but has no post-state.
- [`lantern_seen_restore`](#function-lantern_seen_restore): gives the parts of a `Seen` back the counts they had.
- [`lantern_seen_prune`](#function-lantern_seen_prune): drops the entries of past epochs and slots from a `Seen`.
- [`lantern_seen_floors`](#function-lantern_seen_floors): the bounds lantern_seen_prune drops entries below.
- [`lantern_seen_known`](#function-lantern_seen_known): whether the store or seen knows the root or hash of a `SeenRoot` below the finalized slot.
- [`lantern_validate_beacon_block_gossip`](#function-lantern_validate_beacon_block_gossip): topic `beacon_block`.
- [`lantern_validate_blinded_block_gossip`](#function-lantern_validate_blinded_block_gossip): the checks of topic `beacon_block` on a blinded block (beacon-api.md, publishBlindedBlockV2), from bellatrix.
- [`lantern_validate_beacon_aggregate_and_proof_gossip`](#function-lantern_validate_beacon_aggregate_and_proof_gossip): topic `beacon_aggregate_and_proof`.
- [`lantern_validate_beacon_attestation_gossip`](#function-lantern_validate_beacon_attestation_gossip): topic `beacon_attestation_{subnet_id}`.
- [`lantern_validate_voluntary_exit_gossip`](#function-lantern_validate_voluntary_exit_gossip): topic `voluntary_exit`.
- [`lantern_validate_proposer_slashing_gossip`](#function-lantern_validate_proposer_slashing_gossip): topic `proposer_slashing`.
- [`lantern_validate_attester_slashing_gossip`](#function-lantern_validate_attester_slashing_gossip): topic `attester_slashing`.
- [`lantern_validate_sync_committee_contribution_and_proof_gossip`](#function-lantern_validate_sync_committee_contribution_and_proof_gossip): topic `sync_committee_contribution_and_proof`.
- [`lantern_validate_sync_committee_message_gossip`](#function-lantern_validate_sync_committee_message_gossip): topic `sync_committee_{subnet_id}`.
- [`lantern_validate_bls_to_execution_change_gossip`](#function-lantern_validate_bls_to_execution_change_gossip): topic `bls_to_execution_change`.
- [`lantern_validate_blob_sidecar_gossip`](#function-lantern_validate_blob_sidecar_gossip): topic `blob_sidecar_{subnet_id}`.
- [`lantern_validate_data_column_sidecar_gossip`](#function-lantern_validate_data_column_sidecar_gossip): topic `data_column_sidecar_{subnet_id}`.
- [`lantern_validate_partial_data_column_sidecar_gossip`](#function-lantern_validate_partial_data_column_sidecar_gossip): partial messages of `data_column_sidecar_{subnet_id}`.
- [`lantern_validate_execution_payload_envelope_gossip`](#function-lantern_validate_execution_payload_envelope_gossip): topic `execution_payload`, gloas.
- [`lantern_validate_payload_attestation_message_gossip`](#function-lantern_validate_payload_attestation_message_gossip): topic `payload_attestation_message`, gloas.
- [`lantern_validate_execution_payload_bid_gossip`](#function-lantern_validate_execution_payload_bid_gossip): topic `execution_payload_bid`, gloas.
- [`lantern_validate_proposer_preferences_gossip`](#function-lantern_validate_proposer_preferences_gossip): topic `proposer_preferences`, fulu (the epoch before the gloas fork) and gloas.
- [`lantern_block_lookup`](#function-lantern_block_lookup): where a block root is known: as a node of the store, as a block of seen, or not at all.
- [`lantern_checkpoint_is`](#function-lantern_checkpoint_is): whether get_checkpoint_block of a node is a root.
- [`lantern_commitments_in_body`](#function-lantern_commitments_in_body): is_valid_merkle_branch of a list of KZG commitments against a body root.
- [`lantern_finalized_is_ancestor`](#function-lantern_finalized_is_ancestor): whether the store's finalized checkpoint is the checkpoint block of a node.
- [`lantern_finalized_slot`](#function-lantern_finalized_slot): the first slot of the store's finalized epoch.
- [`lantern_sidecar_time`](#function-lantern_sidecar_time): the time checks of a sidecar, before its seen check.
- [`lantern_header_checks`](#function-lantern_header_checks): the checks of a block header that the sidecar topics share.
- [`lantern_is_current_or_previous_epoch`](#function-lantern_is_current_or_previous_epoch): is_current_or_previous_epoch of the p2p spec.
- [`lantern_is_future_epoch`](#function-lantern_is_future_epoch): is_future_epoch of the p2p spec.
- [`lantern_is_future_slot`](#function-lantern_is_future_slot): is_future_slot of the p2p spec.
- [`lantern_is_within_slot_range`](#function-lantern_is_within_slot_range): is_within_slot_range of the p2p spec.
- [`lantern_is_current_or_next_slot`](#function-lantern_is_current_or_next_slot): is_current_or_next_slot of the gloas p2p spec.
- [`lantern_is_past_slot`](#function-lantern_is_past_slot): is_past_slot of the gloas p2p spec.
- [`lantern_is_gas_limit_target_compatible`](#function-lantern_is_gas_limit_target_compatible): is_gas_limit_target_compatible of the gloas p2p spec.
- [`lantern_get_builder_bid_limit`](#function-lantern_get_builder_bid_limit): get_builder_bid_limit of the gloas p2p spec.
- [`lantern_get_max_payload_gas_limit`](#function-lantern_get_max_payload_gas_limit): get_max_payload_gas_limit of the gloas p2p spec.
- [`lantern_is_bid_compatible_with_head`](#function-lantern_is_bid_compatible_with_head): is_bid_compatible_with_head of the gloas p2p spec.
- [`lantern_verify_block_body_operation_limits`](#function-lantern_verify_block_body_operation_limits): verify_block_body_operation_limits of the gloas p2p spec.
- [`lantern_verify_execution_requests_limits`](#function-lantern_verify_execution_requests_limits): verify_execution_requests_limits of the gloas p2p spec.
- [`lantern_verify_attestation_payload_status`](#function-lantern_verify_attestation_payload_status): verify_attestation_payload_status of the gloas p2p spec.
- [`lantern_seen_add_bits`](#function-lantern_seen_add_bits): appends a SeenBits entry to seen.
- [`lantern_seen_add_key`](#function-lantern_seen_add_key): appends a SeenKey entry to seen.
- [`lantern_seen_bits_room`](#function-lantern_seen_bits_room): the free SeenBits entries of seen.
- [`lantern_seen_find_block`](#function-lantern_seen_find_block): the SeenBlock of a root in seen.
- [`lantern_seen_find_header`](#function-lantern_seen_find_header): the SeenHeader of a block root in seen.
- [`lantern_seen_find_key`](#function-lantern_seen_find_key): whether seen holds a SeenKey.
- [`lantern_seen_index`](#function-lantern_seen_index): the index of seen from its keys.
- [`lantern_seen_key_room`](#function-lantern_seen_key_room): the free SeenKey entries of seen.
- [`lantern_seen_superset`](#function-lantern_seen_superset): is_non_strict_superset of the SeenBits of a key, for some bits.
- [`lantern_seen_find_root`](#function-lantern_seen_find_root): the SeenRoot entry of seen with the key of an entry.
- [`lantern_seen_add_root`](#function-lantern_seen_add_root): appends a SeenRoot entry to seen.
- [`lantern_seen_root_room`](#function-lantern_seen_root_room): the free SeenRoot entries of seen.
- [`lantern_verify_signed`](#function-lantern_verify_signed): lantern_verify_with_domain with get_domain of a state.
- [`lantern_sig_find`](#function-lantern_sig_find): the SigTable's answer for a check of keys, a message and a signature.
- [`lantern_verify_signed_cached`](#function-lantern_verify_signed_cached): lantern_verify_signed, with the answer of a SigTable when it holds the check.
- [`lantern_verify_with_domain`](#function-lantern_verify_with_domain): bls.Verify of a public key, the signing root of an object under a domain, and a signature.
- [`lantern_compressed_len`](#function-lantern_compressed_len): the most bytes of the Snappy frames of a payload, by the spec's formula.
- [`lantern_next_fork_epoch`](#function-lantern_next_fork_epoch): next_fork_epoch after an epoch, for the ENR.
- [`lantern_compute_execution_block_hash`](#function-lantern_compute_execution_block_hash): compute_execution_block_hash of the gloas p2p spec.
- [`lantern_compute_ordered_trie_root`](#function-lantern_compute_ordered_trie_root): compute_ordered_trie_root of the gloas p2p spec.
- [`lantern_trie_node`](#function-lantern_trie_node): the RLP of one node of an ordered trie.
- [`lantern_trie_key`](#function-lantern_trie_key): the key at a sorted position of an ordered trie.
- [`lantern_trie_hp`](#function-lantern_trie_hp): the RLP of the hex-prefix encoding of some nibbles of a key.
- [`lantern_rlp_head`](#function-lantern_rlp_head): the RLP header of a string or a list.
- [`lantern_rlp_prefix`](#function-lantern_rlp_prefix): the RLP header and the offset for backward placement.
- [`lantern_rlp_uint`](#function-lantern_rlp_uint): the RLP of an integer.
- [`lantern_rlp_uint256`](#function-lantern_rlp_uint256): the RLP of a 256-bit integer.
- [`lantern_rlp_string`](#function-lantern_rlp_string): the RLP of a byte string.
- [`lantern_keccak_at`](#function-lantern_keccak_at): crypto_keccak256 of bytes in a buffer.
- [`lantern_sha256_at`](#function-lantern_sha256_at): crypto_sha256 of bytes in a buffer.

### Types

- [`RlpHeaderRequest`](#type-rlpheaderrequest) supplies the length and payload kind.
- [`RlpUint256Output`](#type-rlpuint256output) holds a length and the encoded base fee.
- [`RlpHeaderOutput`](#type-rlpheaderoutput) holds a cursor and the encoded header or integer.

- [`NodeID`](#type-nodeid): the discv5 node ID as a number.
- [`GossipTopic`](#type-gossiptopic): a gossip topic: its fork digest, name and subnet.
- [`Seen`](#type-seen): the spec's `Seen`, and the blocks known without a post-state.
- [`SeenRoom`](#type-seenroom): the capacities of a `Seen`.
- [`SeenKey`](#type-seenkey): | Offset | Field | Type | Meaning |.
- [`SeenBits`](#type-seenbits): | Offset | Field | Type | Meaning |.
- [`SeenBlock`](#type-seenblock): | Offset | Field | Type | Meaning |.
- [`SeenHeader`](#type-seenheader): | Offset | Field | Type | Meaning |.
- [`SeenRoot`](#type-seenroot): one entry of a gloas set of `Seen` keyed by roots or hashes.

## Spec

- Document: [consensus-specs v1.7.0-beta.5](https://github.com/ethereum/consensus-specs/tree/36888ee87b0faa6ad7804b017a0184e8e6e6a1c6/specs), each function at its latest definition from phase0 to gloas.
- Section: `fulu/das-core.md`, Custody; `p2p-interface.md` of phase0, altair, bellatrix, capella, deneb, electra, fulu and gloas, and `partial-columns/p2p-interface.md` of fulu and gloas: Helpers, Maximum message sizes, The gossip domain, ENR structure, Attestation subnet subscription; `fulu/beacon-chain.md`, compute_fork_digest; the helpers they call from `validator.md` of phase0, altair, deneb and electra.

## Function `lantern_get_custody_groups`

The custody_group_count custody groups of node_id, in ascending order.

### Signature

```
lantern_get_custody_groups(node_id, custody_group_count, config, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `node_id` | input | `NodeID` |
| `custody_group_count` | input | u64 |
| `config` | input | `Config` |
| `out` | output | `IndexList` |

### Returns

- `LANTERN_OK`: `out` holds the groups.
- `LANTERN_BUFFER_TOO_SMALL`: `out` has room for fewer than custody_group_count entries.
- `LANTERN_INVALID_CUSTODY_GROUP`: custody_group_count is above `NUMBER_OF_CUSTODY_GROUPS`.

### Caller must

- The values of `config` are those of [Type Config](helpers.md#type-config); `NUMBER_OF_COLUMNS` is a preset value.

### Function does

- With custody_group_count equal to `NUMBER_OF_CUSTODY_GROUPS`, writes 0 to `NUMBER_OF_CUSTODY_GROUPS` - 1.
- Otherwise hashes current_id from node_id up: the group is bytes_to_uint64(sha256(uint_to_bytes(current_id))[0:8]) % `NUMBER_OF_CUSTODY_GROUPS`, where uint_to_bytes gives the 32 bytes of the Uint256, little endian.
- Keeps the groups sorted as it adds them, so a group already in the list is found where it would go; the spec appends, then sorts.
- current_id wraps from UINT256_MAX to 0, as a 256-bit add does.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 160 bytes on ARM64, 160 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_custody_groups` in the object of fulu and gloas, with `_` before it on macOS; `lantern_get_custody_groups` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `node_id`, `custody_group_count`, `config`, `out`.

## Function `lantern_compute_columns_for_custody_group`

The columns `NUMBER_OF_CUSTODY_GROUPS` * i + custody_group, for i from 0 below `NUMBER_OF_COLUMNS` // `NUMBER_OF_CUSTODY_GROUPS`.

### Signature

```
lantern_compute_columns_for_custody_group(custody_group, config, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `custody_group` | input | u64 |
| `config` | input | `Config` |
| `out` | output | `IndexList` |

### Returns

- `LANTERN_OK`: `out` holds the columns, in ascending order.
- `LANTERN_BUFFER_TOO_SMALL`: `out` has room for fewer than `NUMBER_OF_COLUMNS` // `NUMBER_OF_CUSTODY_GROUPS` entries.
- `LANTERN_INVALID_CUSTODY_GROUP`: custody_group is not below `NUMBER_OF_CUSTODY_GROUPS`.

### Caller must

- Call on `fulu` or `gloas`; the values of `config` are those of [Type Config](helpers.md#type-config) and `NUMBER_OF_COLUMNS` (`128` for both `mainnet` and `minimal`) is a preset value.
- Pass valid, 8-byte aligned, non-wrapping pointers `custody_group` (8 readable bytes), `config` (1928 readable bytes `CONFIG_SIZE`), and `out` (`out.size` writable bytes at `out + 0` with `out.size >= 8`), with `out` byte-disjoint from `custody_group` and `config` (`Apart`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Reads the 64-bit little-endian `NUMBER_OF_CUSTODY_GROUPS` (`G`) at `config + 296` and `custody_group` (`g`) at `custody_group + 0`, matching `EthLib.Consensus.DataAvailability.Custody.computeColumnsForCustodyGroup`.
- If `g >= G`, leaves memory unchanged and returns `LANTERN_INVALID_CUSTODY_GROUP` (`42`).
- Otherwise computes `count = 128 / G`, reads `out.size` at `out + 0`, and if `out.size < 24 + 8 * count`, leaves memory unchanged and returns `LANTERN_BUFFER_TOO_SMALL` (`1`).
- Otherwise writes `out.offset = 24` at `out + 8`, `out.count = count` at `out + 16`, and each 64-bit column index `G * i + g` at `out + 24 + 8 * i` for `0 <= i < count`, leaves all other memory unchanged (preserving `out.size` at `out + 0`), and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_compute_columns_for_custody_group` in the object of fulu and gloas, with `_` before it on macOS; `lantern_compute_columns_for_custody_group` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `custody_group`, `config`, `out`.

### Reference

- `lean/Reference/LanternReference/ComputeColumnsForCustodyGroup.lean`: `Lantern.Reference.ComputeColumnsForCustodyGroup.spec` backed by `EthLib.Consensus.DataAvailability.Custody.computeColumnsForCustodyGroup` (`EthLib.Consensus.Config.NUMBER_OF_CUSTODY_GROUPS`, `EthLib.Consensus.Preset.NUMBER_OF_COLUMNS = 128`), with `Lantern.Reference.ComputeColumnsForCustodyGroup.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_compute_columns_for_custody_group.Equal`): `Lantern.X86_64.lantern_compute_columns_for_custody_group.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 661`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_compute_columns_for_custody_group.Equal`): `Lantern.ARM64.lantern_compute_columns_for_custody_group.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 23 + 4 * (128 / custodyGroups m a)`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_compute_columns_for_custody_group.Equal`): `Lantern.RISCV64.lantern_compute_columns_for_custody_group.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 17 + 5 * (128 / custodyGroups m a)`, `stackBound = 0`).

## Function `lantern_compute_subnet_for_data_column_sidecar`

column_index % `DATA_COLUMN_SIDECAR_SUBNET_COUNT`.

### Signature

```
lantern_compute_subnet_for_data_column_sidecar(column_index, config, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `column_index` | input | u64 |
| `config` | input | `Config` |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`: `out` holds the subnet.
- `LANTERN_INVALID_OVERFLOW`: `DATA_COLUMN_SIDECAR_SUBNET_COUNT` is 0, so the spec's modulo raises.

### Caller must

- Call only on the Fulu or Gloas fork (`fulu` or `gloas`).
- Pass a valid, readable 8-byte pointer `column_index` aligned to 8 bytes (`column_index % 8 == 0`, `Fits column_index 8`), a valid, readable `CONFIG_SIZE`-byte (`1928`-byte) pointer `config` aligned to 8 bytes (`config % 8 == 0`, `Fits config 1928`), and a valid, writable 8-byte pointer `out` aligned to 8 bytes (`out % 8 == 0`, `Fits out 8`).
- Keep `out` disjoint from `column_index` (`Apart out 8 column_index 8`) and disjoint from `config` (`Apart out 8 config 1928`).
- The values of `config` are those of [Type Config](helpers.md#type-config); `NUMBER_OF_COLUMNS` is a preset value.

### Function does

- Reads the 64-bit `DATA_COLUMN_SIDECAR_SUBNET_COUNT` field from `config` at byte offset `312`.
- If the subnet count is `0`, returns `LANTERN_INVALID_OVERFLOW` (`4`) without modifying `out` or any other memory.
- Otherwise, reads the 64-bit `column_index`, writes `(column_index % subnet_count)` as a little-endian 64-bit unsigned integer to `out`, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_compute_subnet_for_data_column_sidecar` in the object of fulu and gloas, with `_` before it on macOS; `lantern_compute_subnet_for_data_column_sidecar` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `column_index`, `config`, `out`.

### Reference

- `lean/Reference/LanternReference/ComputeSubnetForDataColumnSidecar.lean`: `Lantern.Reference.ComputeSubnetForDataColumnSidecar.spec` backed by `ImportedEthLib` (`EthLib.Consensus.computeSubnetForDataColumnSidecar`), with `Lantern.Reference.ComputeSubnetForDataColumnSidecar.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_compute_subnet_for_data_column_sidecar.Equal`): `Lantern.X86_64.lantern_compute_subnet_for_data_column_sidecar.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 10`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_compute_subnet_for_data_column_sidecar.Equal`): `Lantern.ARM64.lantern_compute_subnet_for_data_column_sidecar.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 10`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_compute_subnet_for_data_column_sidecar.Equal`): `Lantern.RISCV64.lantern_compute_subnet_for_data_column_sidecar.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 7`, `stackBound = 0`).

## Function `lantern_verify_data_column_sidecar_inclusion_proof`

is_valid_merkle_branch of hash_tree_root(sidecar.kzg_commitments) with `kzg_commitments_inclusion_proof`, depth `KZG_COMMITMENTS_INCLUSION_PROOF_DEPTH`, the subtree index of `blob_kzg_commitments` in `BeaconBlockBody`, and the header's `body_root`.

### Signature

```
lantern_verify_data_column_sidecar_inclusion_proof(sidecar, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `sidecar` | input | `DataColumnSidecar` |
| `scratch` | scratch | `Scratch` |
| `out` | output | u64: 1 or 0 |

### Returns

- `LANTERN_OK`: `out` holds the result.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` has fewer than `LANTERN_SCRATCH_FIXED` + 24 + 48 * the commitment count bytes, rounded up to 8.

### Function does

- The subtree index is get_subtree_index(get_generalized_index(BeaconBlockBody, "blob_kzg_commitments")): 11, from the body's 13 fields.
- Hashes the list from a standalone copy in scratch, with the descriptor `lantern_type_BlobKZGCommitments`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 32 bytes on x86-64 (return address included), 32 bytes on ARM64, 32 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_verify_data_column_sidecar_inclusion_proof` in the object of fulu, with `_` before it on macOS; `lantern_verify_data_column_sidecar_inclusion_proof` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `sidecar`, `scratch`, `out`.

## Function `lantern_verify_partial_data_column_header_inclusion_proof`

The check of lantern_verify_data_column_sidecar_inclusion_proof on the fields of a `PartialDataColumnHeader`.

### Signature

```
lantern_verify_partial_data_column_header_inclusion_proof(header, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `header` | input | `PartialDataColumnHeader` |
| `scratch` | scratch | `Scratch` |
| `out` | output | u64: 1 or 0 |

### Returns

- As lantern_verify_data_column_sidecar_inclusion_proof.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 32 bytes on x86-64 (return address included), 32 bytes on ARM64, 32 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_verify_partial_data_column_header_inclusion_proof` in the object of fulu, with `_` before it on macOS; `lantern_verify_partial_data_column_header_inclusion_proof` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `header`, `scratch`, `out`.

## Function `lantern_verify_partial_data_column_sidecar_kzg_proofs`

verify_cell_kzg_proof_batch of the commitments of the cells present in the bitmap, the column index as each cell index, the partial column and its proofs.

### Signature

```
lantern_verify_partial_data_column_sidecar_kzg_proofs(sidecar, header, column_index, settings, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `sidecar` | input | `PartialDataColumnSidecar` |
| `header` | input | `PartialDataColumnHeader`: its `kzg_commitments` are the spec's `all_commitments` |
| `column_index` | input | u64 |
| `settings` | input | asm-crypto `KzgSettings` |
| `scratch` | scratch | `Scratch` |
| `out` | output | u64: 1 or 0 |

### Returns

- `LANTERN_OK`: `out` holds the result; 0 also when a set bit of the bitmap is not below the number of commitments, where the spec's indexing raises, or when the cells and proofs are not one per set bit.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` has fewer than `DA_SCRATCH_FIXED` + n * `DA_SCRATCH_PER_BLOB` bytes, n the number of cells.

### Function does

- Verifies the KZG proofs of cells with `crypto_kzg_verify_cell_kzg_proof_batch` of asm-crypto.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 128 bytes on x86-64 (return address included), 128 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_verify_partial_data_column_sidecar_kzg_proofs` in the object of fulu and gloas, with `_` before it on macOS; `lantern_verify_partial_data_column_sidecar_kzg_proofs` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `sidecar`, `header`, `column_index`, `settings`, `scratch`, `out`.

## Function `lantern_compute_subnet_for_blob_sidecar`

blob_index % `BLOB_SIDECAR_SUBNET_COUNT` (deneb), or % `BLOB_SIDECAR_SUBNET_COUNT_ELECTRA` (electra).

### Signature

```
lantern_compute_subnet_for_blob_sidecar(blob_index, config, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `blob_index` | input | u64 |
| `config` | input | `Config` |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`: `out` holds the subnet.
- `LANTERN_INVALID_OVERFLOW`: the subnet count is 0, so the spec's modulo raises.

### Caller must

- Call only on the Deneb or Electra fork (`deneb` or `electra`).
- Pass a valid, readable 8-byte pointer `blob_index` aligned to 8 bytes (`blob_index % 8 == 0`, `Fits blob_index 8`), a valid, readable `CONFIG_SIZE`-byte (`1928`-byte) pointer `config` aligned to 8 bytes (`config % 8 == 0`, `Fits config 1928`), and a valid, writable 8-byte pointer `out` aligned to 8 bytes (`out % 8 == 0`, `Fits out 8`).
- Keep `out` disjoint from `blob_index` (`Apart out 8 blob_index 8`) and disjoint from `config` (`Apart out 8 config 1928`).
- The values of `config` are those of [Type Config](helpers.md#type-config); `NUMBER_OF_COLUMNS` is a preset value.

### Function does

- Reads the 64-bit `BLOB_SIDECAR_SUBNET_COUNT` field from `config` at byte offset `1032` in Deneb or `BLOB_SIDECAR_SUBNET_COUNT_ELECTRA` at byte offset `1040` in Electra.
- If the subnet count is `0`, returns `LANTERN_INVALID_OVERFLOW` (`4`) without modifying `out` or any other memory.
- Otherwise, reads the 64-bit `blob_index`, writes `(blob_index % subnet_count)` as a little-endian 64-bit unsigned integer to `out`, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_compute_subnet_for_blob_sidecar` in the object of deneb to electra, with `_` before it on macOS; `lantern_compute_subnet_for_blob_sidecar` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `blob_index`, `config`, `out`.

### Reference

- `lean/Reference/LanternReference/ComputeSubnetForBlobSidecar.lean`: `Lantern.Reference.ComputeSubnetForBlobSidecar.spec` backed by `ImportedEthLib` (`EthLib.Consensus.computeSubnetForBlobSidecar`), with `Lantern.Reference.ComputeSubnetForBlobSidecar.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_compute_subnet_for_blob_sidecar.Equal`): `Lantern.X86_64.lantern_compute_subnet_for_blob_sidecar.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 10`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_compute_subnet_for_blob_sidecar.Equal`): `Lantern.ARM64.lantern_compute_subnet_for_blob_sidecar.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 10`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_compute_subnet_for_blob_sidecar.Equal`): `Lantern.RISCV64.lantern_compute_subnet_for_blob_sidecar.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 7`, `stackBound = 0`).

## Function `lantern_verify_blob_sidecar_inclusion_proof`

is_valid_merkle_branch of hash_tree_root(sidecar.kzg_commitment) with `kzg_commitment_inclusion_proof`, depth `KZG_COMMITMENT_INCLUSION_PROOF_DEPTH`, the subtree index of `blob_kzg_commitments[sidecar.index]` in `BeaconBlockBody`, and the header's `body_root`.

### Signature

```
lantern_verify_blob_sidecar_inclusion_proof(sidecar, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `sidecar` | input | `BlobSidecar` |
| `out` | output | u64: 1 or 0 |

### Returns

- `LANTERN_OK`: `out` holds the result.

### Function does

- The subtree index is 11 * 2^(`KZG_COMMITMENT_INCLUSION_PROOF_DEPTH` - 4) + sidecar.index: field 11 of the body's 16 leaves, the list's data root, then the element. The low `KZG_COMMITMENT_INCLUSION_PROOF_DEPTH` bits are those of the spec's index for any sidecar.index.
- hash_tree_root of the commitment is the SHA-256 of its 48 bytes and 16 zero bytes.
- The core does not assemble when 2^(`KZG_COMMITMENT_INCLUSION_PROOF_DEPTH` - 5) is not `MAX_BLOB_COMMITMENTS_PER_BLOCK`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 208 bytes on x86-64 (return address included), 224 bytes on ARM64, 208 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_verify_blob_sidecar_inclusion_proof` in the object of deneb to electra, with `_` before it on macOS; `lantern_verify_blob_sidecar_inclusion_proof` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `sidecar`, `out`.

## Function `lantern_compute_fork_version`

The version of the last fork, up to the object's fork, whose epoch is at most epoch.

### Signature

```
lantern_compute_fork_version(epoch, config, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `epoch` | input | u64 |
| `config` | input | `Config` |
| `out` | output | Version, 4 bytes |

### Returns

- `LANTERN_OK`, always.

### Caller must

- The values of `config` are those of [Type Config](helpers.md#type-config); `NUMBER_OF_COLUMNS` is a preset value.

### Function does

- Phase0 gives `GENESIS_FORK_VERSION` for every epoch. Each later fork adds its own fork's epoch and version, as its p2p-interface.md does.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_compute_fork_version` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_compute_fork_version` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `epoch`, `config`, `out`.

### Reference

- `lean/Reference/LanternReference/ComputeForkVersion.lean`: `Lantern.Reference.ComputeForkVersion.spec` backed by `ImportedEthLib` (`EthLib.Consensus.Config.computeForkVersion` / `EthLib.Consensus.ForkSchedule.computeForkVersion`), with `Lantern.Reference.ComputeForkVersion.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_compute_fork_version.Equal`): `Lantern.X86_64.lantern_compute_fork_version.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 50`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_compute_fork_version.Equal`): `Lantern.ARM64.lantern_compute_fork_version.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 49`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_compute_fork_version.Equal`): `Lantern.RISCV64.lantern_compute_fork_version.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 50`, `stackBound = 0`).

## Function `lantern_compute_fork_digest`

The first 4 bytes of compute_fork_data_root(compute_fork_version(epoch), genesis_validators_root).

### Signature

```
lantern_compute_fork_digest(genesis_validators_root, epoch, config, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `genesis_validators_root` | input | Root |
| `epoch` | input | u64 |
| `config` | input | `Config` |
| `scratch` | scratch | `Scratch` |
| `out` | output | ForkDigest, 4 bytes |

### Returns

- `LANTERN_OK`: `out` holds the digest.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` has fewer than `LANTERN_SCRATCH_FIXED` bytes.

### Caller must

- The values of `config` are those of [Type Config](helpers.md#type-config); `NUMBER_OF_COLUMNS` is a preset value.

### Function does

- Fulu: at an epoch from `FULU_FORK_EPOCH` on, xors the 4 bytes with the first 4 bytes of sha256(uint_to_bytes(epoch) + uint_to_bytes(max_blobs_per_block)) of get_blob_parameters(epoch).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 160 bytes on ARM64, 160 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_compute_fork_digest` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_compute_fork_digest` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `genesis_validators_root`, `epoch`, `config`, `scratch`, `out`.

## Function `lantern_compute_attestation_subnet_prefix_bits`

ceillog2(`ATTESTATION_SUBNET_COUNT`) + `ATTESTATION_SUBNET_EXTRA_BITS`.

### Signature

```
lantern_compute_attestation_subnet_prefix_bits(config, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `config` | input | [`Config`](helpers.md#type-config) |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`: `out` holds the number of bits.
- `LANTERN_INVALID_OVERFLOW`: the sum does not fit in a u64.

### Caller must

- The values of `config` are those of [Type Config](helpers.md#type-config); `NUMBER_OF_COLUMNS` is a preset value.
- `config` points to an 8-byte aligned, non-wrapping `Config` buffer (`1928` bytes) with `u64` at `config + 1128` (`ATTESTATION_SUBNET_COUNT`) equal to `64`.
- `out` points to an 8-byte aligned, non-wrapping 8-byte `u64` output buffer, byte-disjoint from `config`.

### Function does

- Reads the `u64` `ATTESTATION_SUBNET_EXTRA_BITS` field at `config + 368` (`8` bytes).
- Computes `ceillog2(64) + ATTESTATION_SUBNET_EXTRA_BITS = 6 + ATTESTATION_SUBNET_EXTRA_BITS`.
- On no overflow (`< 2^64`), writes the sum as a `u64` to `out` and returns `LANTERN_OK` (`0`).
- On `u64` overflow (`>= 2^64`), leaves `out` unmodified and returns `LANTERN_INVALID_OVERFLOW` (`4`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_compute_attestation_subnet_prefix_bits` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_compute_attestation_subnet_prefix_bits` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `config`, `out`.

### Reference

- `EthLib` reference: `EthLib.Networking.Gossip.computeAttestationSubnetPrefixBits` (`EthLib.Networking.Gossip.Subnet`, `ImportedEthLib`).
- Lean contract: `LanternReference.ComputeAttestationSubnetPrefixBits` (`Lantern.Reference.ComputeAttestationSubnetPrefixBits.spec`, `Lantern.Reference.ComputeAttestationSubnetPrefixBits.capacity`).

### Proofs

- Reference spec (`EthLib`-backed): `LanternReference.ComputeAttestationSubnetPrefixBits` (`Lantern.Reference.ComputeAttestationSubnetPrefixBits`).
- x86-64: `Lantern.X86_64.lantern_compute_attestation_subnet_prefix_bits.equal`, `publicTrace`, `nonVacuity` (`LanternProofs.X86_64.lantern_compute_attestation_subnet_prefix_bits.Equal`, `x86lean` `X86.step`).
- ARM64: `Lantern.ARM64.lantern_compute_attestation_subnet_prefix_bits.equal`, `publicTrace`, `nonVacuity` (`LanternProofs.ARM64.lantern_compute_attestation_subnet_prefix_bits.Equal`, `Arm64.Trusted.ISA`).
- RISC-V: `Lantern.RISCV64.lantern_compute_attestation_subnet_prefix_bits.equal`, `publicTrace`, `nonVacuity` (`LanternProofs.RISCV64.lantern_compute_attestation_subnet_prefix_bits.Equal`, Sail `LeanRV64D` `stepScalar`).
- Registered in `lean/verification-scope.json` under `equal.functions.lantern_compute_attestation_subnet_prefix_bits`.

## Function `lantern_compute_min_epochs_for_block_requests`

`MIN_VALIDATOR_WITHDRAWABILITY_DELAY` + `CHURN_LIMIT_QUOTIENT` // 2 (phase0 to fulu); `MIN_VALIDATOR_WITHDRAWABILITY_DELAY` + (3 * `CHURN_LIMIT_QUOTIENT_GLOAS` * `CONSOLIDATION_CHURN_LIMIT_QUOTIENT` // (2 * `CONSOLIDATION_CHURN_LIMIT_QUOTIENT` + 3 * `CHURN_LIMIT_QUOTIENT_GLOAS`)) // 2 (gloas).

### Signature

```
lantern_compute_min_epochs_for_block_requests(config, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `config` | input | [`Config`](helpers.md#type-config) |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`: `out` holds the epochs.
- `LANTERN_INVALID_OVERFLOW`: where the spec raises: a product, a sum or the result does not fit in a u64, or the gloas denominator is 0.

### Caller must

- Invoke one of the `phase0` to `gloas` fork objects (`Fork.phase0` through `Fork.gloas`).
- Pass a readable [`Config`](helpers.md#type-config) struct pointer `config` (1928 bytes, 8-byte aligned, `config % 8 == 0`, `Fits config 1928`) whose values follow [Type Config](helpers.md#type-config); `NUMBER_OF_COLUMNS` is a preset value.
- Pass a writable 8-byte `out` pointer (`out % 8 == 0`, `Fits out 8`) disjoint from `[config, config + 1928)` (`Apart config 1928 out 8`), and satisfy the core ABI entry contract (`LanternProofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`).

### Function does

- On `phase0` through `fulu` (`a.fork != .gloas`): reads `MIN_VALIDATOR_WITHDRAWABILITY_DELAY` (`u64` at `config + 128`) and `CHURN_LIMIT_QUOTIENT` (`u64` at `config + 160`) and computes `MIN_VALIDATOR_WITHDRAWABILITY_DELAY + CHURN_LIMIT_QUOTIENT // 2` via checked `u64` addition (`EthLib.Consensus.Config.computeMinEpochsForBlockRequests`).
- On `gloas` (`a.fork == .gloas`): reads `CHURN_LIMIT_QUOTIENT_GLOAS` (`u64` at `config + 1368`), `CONSOLIDATION_CHURN_LIMIT_QUOTIENT` (`u64` at `config + 1376`), and (when intermediate arithmetic does not overflow and the denominator is nonzero) `MIN_VALIDATOR_WITHDRAWABILITY_DELAY` (`u64` at `config + 128`), and computes `MIN_VALIDATOR_WITHDRAWABILITY_DELAY + ((3 * CHURN_LIMIT_QUOTIENT_GLOAS * CONSOLIDATION_CHURN_LIMIT_QUOTIENT) // (2 * CONSOLIDATION_CHURN_LIMIT_QUOTIENT + 3 * CHURN_LIMIT_QUOTIENT_GLOAS)) // 2` via checked `u64` arithmetic (`EthLib.Consensus.Config.computeMinEpochsForBlockRequests`).
- If checked arithmetic succeeds (`< 2^64` and nonzero denominator on `gloas`), writes the resulting `u64` in little-endian to `out`, leaves all bytes outside `[out, out + 8)` unchanged, and returns `LANTERN_OK` (`0`).
- If any intermediate multiplication/addition overflows `u64`, the final sum overflows `u64`, or the `gloas` denominator is `0`, leaves all bytes in memory unchanged and returns `LANTERN_INVALID_OVERFLOW` (`4`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_compute_min_epochs_for_block_requests` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_compute_min_epochs_for_block_requests` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `config`, `out`.

### Reference

- `lean/Reference/LanternReference/ComputeMinEpochsForBlockRequests.lean`: `Lantern.Reference.ComputeMinEpochsForBlockRequests.spec` backed by `ImportedEthLib` (`EthLib.Consensus.Config.computeMinEpochsForBlockRequests`), with `Lantern.Reference.ComputeMinEpochsForBlockRequests.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_compute_min_epochs_for_block_requests.Equal`): `Lantern.X86_64.lantern_compute_min_epochs_for_block_requests.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = if a.fork == .gloas then 22 else 7`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_compute_min_epochs_for_block_requests.Equal`): `Lantern.ARM64.lantern_compute_min_epochs_for_block_requests.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = if a.fork == .gloas then 21 else 7`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_compute_min_epochs_for_block_requests.Equal`): `Lantern.RISCV64.lantern_compute_min_epochs_for_block_requests.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = if a.fork = .gloas then 22 else 8`, `stackBound = 0`).

## Function `lantern_max_compressed_len`

32 + n + n // 6: the longest Snappy output for n bytes of input.

### Signature

```
lantern_max_compressed_len(n, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `n` | input | u64 |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`: `out` holds the length.
- `LANTERN_INVALID_OVERFLOW`: the length does not fit in a u64.

### Caller must

- Pass 8-byte aligned, non-wrapping pointers `n` (8-byte readable `u64`) and `out` (8-byte writable `u64`) that are byte-disjoint (`Apart a.n 8 a.out 8`), obeying the core ISA ABI (`ARCHITECTURE.md` section 6) with an aligned return address and valid caller stack frame.

### Function does

- Reads the `u64` value at `n` and calls `lantern_compressed_len` to compute `32 + n + n // 6`.
- If it fits in a `u64`, writes the 8-byte `u64` length to `out` and returns `LANTERN_OK` (`0`).
- On 64-bit overflow, leaves `out` unchanged and returns `LANTERN_INVALID_OVERFLOW` (`4`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 32 bytes on ARM64, 32 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_max_compressed_len` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_max_compressed_len` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `n`, `out`.

### Reference

- `EthLib` reference: `EthLib.Networking.ReqResp.Encoding.maxCompressedLen`.
- Lean contract: `LanternReference.MaxCompressedLen` (`Lantern.Reference.MaxCompressedLen.spec`).

### Proofs

- Reference spec (`EthLib`-backed): `LanternReference.MaxCompressedLen` (`Lantern.Reference.MaxCompressedLen`).
- **x86-64** (`LanternProofs.X86_64.lantern_max_compressed_len.Equal`): `Lantern.X86_64.lantern_max_compressed_len.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 15`, `stackBound = 16`).
- **ARM64** (`LanternProofs.ARM64.lantern_max_compressed_len.Equal`): `Lantern.ARM64.lantern_max_compressed_len.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 17`, `stackBound = 32`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_max_compressed_len.Equal`): `Lantern.RISCV64.lantern_max_compressed_len.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 6 + (if 2 ^ 64 ≤ n + 32 then 6 else 8) + (if 2 ^ 64 ≤ boundNat n then 5 else 7)`, `stackBound = 32`).
- Registered in `lean/verification-scope.json` under `equal.functions.lantern_max_compressed_len`.

## Function `lantern_max_message_size`

max(max_compressed_len(`MAX_PAYLOAD_SIZE`) + 1024, 1048576).

### Signature

```
lantern_max_message_size(config, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `config` | input | [`Config`](helpers.md#type-config) |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`: `out` holds the size.
- `LANTERN_INVALID_OVERFLOW`: a sum does not fit in a u64.

### Caller must

- The values of `config` are those of [Type Config](helpers.md#type-config); `NUMBER_OF_COLUMNS` is a preset value.
- Pass 8-byte aligned, non-wrapping pointers `config` (1928-byte readable [`Config`](helpers.md#type-config)) and `out` (8-byte writable `u64`) that are byte-disjoint (`Apart a.config 1928 a.out 8`), obeying the core ISA ABI (`ARCHITECTURE.md` section 6) with an aligned return address and valid caller stack frame.

### Function does

- Reads the `u64` field `MAX_PAYLOAD_SIZE` at offset `336` of `config` and calls `lantern_compressed_len` to compute `32 + n + n // 6`.
- If `lantern_compressed_len` succeeds and adding `1024` fits in a `u64`, takes `max(..., 1048576)`, writes the 8-byte `u64` size to `out`, and returns `LANTERN_OK` (`0`).
- On 64-bit overflow, leaves `out` unchanged and returns `LANTERN_INVALID_OVERFLOW` (`4`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 32 bytes on ARM64, 32 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_max_message_size` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_max_message_size` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `config`, `out`.

### Reference

- `EthLib` reference: `EthLib.Networking.ReqResp.Encoding.maxMessageSize`.
- Lean contract: `LanternReference.MaxMessageSize` (`Lantern.Reference.MaxMessageSize.spec`).

### Proofs

- Reference spec (`EthLib`-backed): `LanternReference.MaxMessageSize` (`Lantern.Reference.MaxMessageSize`).
- **x86-64** (`LanternProofs.X86_64.lantern_max_message_size.Equal`): `Lantern.X86_64.lantern_max_message_size.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 20`, `stackBound = 16`).
- **ARM64** (`LanternProofs.ARM64.lantern_max_message_size.Equal`): `Lantern.ARM64.lantern_max_message_size.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 22`, `stackBound = 32`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_max_message_size.Equal`): `Lantern.RISCV64.lantern_max_message_size.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 6 + (if 2 ^ 64 ≤ maxPayloadSizeAt m a.config + 32 then 6 else 8) + (if 2 ^ 64 ≤ boundNat (maxPayloadSizeAt m a.config) then 5 else if 2 ^ 64 ≤ framedNat (maxPayloadSizeAt m a.config) then 7 else if 1048576 ≤ framedNat (maxPayloadSizeAt m a.config) then 11 else 12)`, `stackBound = 32`).
- Registered in `lean/verification-scope.json` under `equal.functions.lantern_max_message_size`.

## Function `lantern_compute_subscribed_subnet`

The attestation subnet index of node_id at epoch: its prefix, shuffled by the subscription period of epoch, plus index, modulo `ATTESTATION_SUBNET_COUNT`.

### Signature

```
lantern_compute_subscribed_subnet(node_id, epoch, index, config, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `node_id` | input | `NodeID` |
| `epoch` | input | u64 |
| `index` | input | u64 |
| `config` | input | `Config` |
| `scratch` | scratch | `Scratch` |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`: `out` holds the subnet.
- `LANTERN_INVALID_OVERFLOW`: where the spec raises: `EPOCHS_PER_SUBNET_SUBSCRIPTION` is 0, epoch + the node offset or the shuffled prefix + index does not fit in a u64, or prefix_bits is 64 or more, so 1 << prefix_bits is not a Uint64.

### Caller must

- The values of `config` are those of [Type Config](helpers.md#type-config); `NUMBER_OF_COLUMNS` is a preset value.

### Function does

- prefix_bits is lantern_compute_attestation_subnet_prefix_bits; the node offset is node_id % `EPOCHS_PER_SUBNET_SUBSCRIPTION`, over all 256 bits.
- The permutation seed is sha256(uint_to_bytes((epoch + node offset) // `EPOCHS_PER_SUBNET_SUBSCRIPTION`)).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 176 bytes on x86-64 (return address included), 176 bytes on ARM64, 176 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_compute_subscribed_subnet` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_compute_subscribed_subnet` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `node_id`, `epoch`, `index`, `config`, `scratch`, `out`.

## Function `lantern_compute_subscribed_subnets`

lantern_compute_subscribed_subnet(node_id, epoch, index) for index from 0 below `SUBNETS_PER_NODE`.

### Signature

```
lantern_compute_subscribed_subnets(node_id, epoch, config, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `node_id` | input | `NodeID` |
| `epoch` | input | u64 |
| `config` | input | `Config` |
| `scratch` | scratch | `Scratch` |
| `out` | output | `IndexList` |

### Returns

- `LANTERN_OK`: `out` holds the subnets, in index order.
- `LANTERN_BUFFER_TOO_SMALL`: `out` has room for fewer than `SUBNETS_PER_NODE` entries, or `scratch` is short.
- `LANTERN_INVALID_OVERFLOW`: as lantern_compute_subscribed_subnet.

### Caller must

- The values of `config` are those of [Type Config](helpers.md#type-config); `NUMBER_OF_COLUMNS` is a preset value.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_compute_subscribed_subnets` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_compute_subscribed_subnets` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `node_id`, `epoch`, `config`, `scratch`, `out`.

## Function `lantern_compute_max_request_blob_sidecars`

`MAX_REQUEST_BLOCKS_DENEB` * `MAX_BLOBS_PER_BLOCK` (deneb), or * `MAX_BLOBS_PER_BLOCK_ELECTRA` (electra).

### Signature

```
lantern_compute_max_request_blob_sidecars(config, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `config` | input | [`Config`](helpers.md#type-config) |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`: `out` holds the number.
- `LANTERN_INVALID_OVERFLOW`: the product does not fit in a u64.

### Caller must

- Invoke a `deneb` or `electra` fork object (`Fork.deneb` or `Fork.electra`).
- Pass a readable [`Config`](helpers.md#type-config) struct pointer `config` (1928 bytes, 8-byte aligned, `Fits config 1928`) whose `NUMBER_OF_COLUMNS` and blob/block fields follow [Type Config](helpers.md#type-config).
- Pass a writable 8-byte `out` pointer (`out % 8 == 0`, `Fits out 8`) disjoint from `[config, config + 1928)` (`Apart config 1928 out 8`), and satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`).

### Function does

- Reads `MAX_REQUEST_BLOCKS_DENEB` (u64 at `config + 320`) and `MAX_BLOBS_PER_BLOCK` (u64 at `config + 920`, on `deneb`) or `MAX_BLOBS_PER_BLOCK_ELECTRA` (u64 at `config + 208`, on `electra`).
- Multiplies the two u64 values (`EthLib.Consensus.computeMaxRequestBlobSidecars` in `EthLib.Consensus.DataAvailability.Blob`).
- If the product is `< 2^64`, writes it as a little-endian `u64` to `out`, leaves all bytes outside `[out, out + 8)` unchanged, and returns `LANTERN_OK` (`0`).
- If the product is `>= 2^64`, leaves all bytes in memory unchanged and returns `LANTERN_INVALID_OVERFLOW` (`4`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_compute_max_request_blob_sidecars` in the object of deneb to electra, with `_` before it on macOS; `lantern_compute_max_request_blob_sidecars` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `config`, `out`.

### Reference

- `lean/Reference/LanternReference/ComputeMaxRequestBlobSidecars.lean`: `Lantern.Reference.ComputeMaxRequestBlobSidecars.spec` backed by `ImportedEthLib` (`EthLib.Consensus.DataAvailability.Blob.computeMaxRequestBlobSidecars`), with `Lantern.Reference.ComputeMaxRequestBlobSidecars.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_compute_max_request_blob_sidecars.Equal`): `Lantern.X86_64.lantern_compute_max_request_blob_sidecars.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 6`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_compute_max_request_blob_sidecars.Equal`): `Lantern.ARM64.lantern_compute_max_request_blob_sidecars.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 8`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_compute_max_request_blob_sidecars.Equal`): `Lantern.RISCV64.lantern_compute_max_request_blob_sidecars.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 8`, `stackBound = 0`).

## Function `lantern_compute_max_request_data_column_sidecars`

`MAX_REQUEST_BLOCKS_DENEB` * `NUMBER_OF_COLUMNS`.

### Signature

```
lantern_compute_max_request_data_column_sidecars(config, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `config` | input | [`Config`](helpers.md#type-config) |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`: `out` holds the number.
- `LANTERN_INVALID_OVERFLOW`: the product does not fit in a u64.

### Caller must

- The values of `config` are those of [Type Config](helpers.md#type-config); `NUMBER_OF_COLUMNS` (`128` for both `mainnet` and `minimal`) is a preset value.
- Pass a valid, readable 1928-byte (`CONFIG_SIZE`) `Config` pointer (`config`) and a valid, writable 8-byte `u64` pointer (`out`), each 8-byte aligned (`config % 8 == 0`, `out % 8 == 0`), fitting within 64-bit address space (`Fits config 1928`, `Fits out 8`), and byte-disjoint (`Apart config 1928 out 8`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Reads the 64-bit little-endian `MAX_REQUEST_BLOCKS_DENEB` at `config + 320` and computes `MAX_REQUEST_BLOCKS_DENEB * NUMBER_OF_COLUMNS` (`NUMBER_OF_COLUMNS = 128`, matching `EthLib.Consensus.computeMaxRequestDataColumnSidecars`).
- If the product fits in `u64` (`< 2^64`), writes the 8-byte little-endian product to `out`, leaves all other memory unchanged, and returns `LANTERN_OK` (`0`).
- If the product overflows `u64` (`≥ 2^64`), leaves memory unchanged and returns `LANTERN_INVALID_OVERFLOW` (`4`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_compute_max_request_data_column_sidecars` in the object of fulu and gloas, with `_` before it on macOS; `lantern_compute_max_request_data_column_sidecars` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `config`, `out`.

### Reference

- `lean/Reference/LanternReference/ComputeMaxRequestDataColumnSidecars.lean`: `Lantern.Reference.ComputeMaxRequestDataColumnSidecars.spec` backed by `ImportedEthLib` (`EthLib.Consensus.computeMaxRequestDataColumnSidecars`, `EthLib.Consensus.Config.MAX_REQUEST_BLOCKS_DENEB`, `EthLib.Consensus.Preset.NUMBER_OF_COLUMNS = 128`), with `Lantern.Reference.ComputeMaxRequestDataColumnSidecars.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_compute_max_request_data_column_sidecars.Equal`): `Lantern.X86_64.lantern_compute_max_request_data_column_sidecars.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 7`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_compute_max_request_data_column_sidecars.Equal`): `Lantern.ARM64.lantern_compute_max_request_data_column_sidecars.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 8`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_compute_max_request_data_column_sidecars.Equal`): `Lantern.RISCV64.lantern_compute_max_request_data_column_sidecars.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 8`, `stackBound = 0`).

## Function `lantern_compute_max_data_column_sidecar_size`

The SSZ bytes of a DataColumnSidecar with max_blobs cells and proofs: max_blobs is the largest of `MAX_BLOBS_PER_BLOCK_ELECTRA` and the `MAX_BLOBS_PER_BLOCK` of every `BLOB_SCHEDULE` entry; 56 fixed bytes, then a Cell (`FIELD_ELEMENTS_PER_CELL` * 32 bytes) and a KZGProof (48 bytes) for each blob.

### Signature

```
lantern_compute_max_data_column_sidecar_size(config, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `config` | input | [`Config`](helpers.md#type-config) |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`: `out` holds the bytes.
- `LANTERN_INVALID_OVERFLOW`: the size does not fit in a u64.

### Caller must

- The values of `config` are those of [Type Config](helpers.md#type-config); `FIELD_ELEMENTS_PER_CELL` (`64` for both `mainnet` and `minimal`) is a preset value.
- Pass a valid, readable 1928-byte (`CONFIG_SIZE`) `Config` pointer (`config`) and a valid, writable 8-byte `u64` pointer (`out`), each 8-byte aligned (`config % 8 == 0`, `out % 8 == 0`), fitting within 64-bit address space (`Fits config 1928`, `Fits out 8`), and byte-disjoint (`Apart config 1928 out 8`), with `BLOB_SCHEDULE` count at `config + 400` at most `32` (`BLOB_SCHEDULE_MAX`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Reads the 64-bit little-endian `MAX_BLOBS_PER_BLOCK_ELECTRA` at `config + 208` and `BLOB_SCHEDULE` count at `config + 400`, scans each of the `count` schedule entries (`config + 408 + 16 * i + 8` for `0 <= i < count`) to find `max_blobs`, and computes `56 + max_blobs * 2096` (`56` fixed bytes plus `FIELD_ELEMENTS_PER_CELL * 32 + 48 = 2096` bytes per blob, matching `EthLib.Consensus.DataAvailability.Column.computeMaxDataColumnSidecarSize`).
- If `56 + max_blobs * 2096` fits in `u64` (`< 2^64`), writes the 8-byte little-endian byte size to `out`, leaves all other memory unchanged, and returns `LANTERN_OK` (`0`).
- If `max_blobs * 2096` or `56 + max_blobs * 2096` overflows `u64` (`≥ 2^64`), leaves memory unchanged and returns `LANTERN_INVALID_OVERFLOW` (`4`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_compute_max_data_column_sidecar_size` in the object of gloas, with `_` before it on macOS; `lantern_compute_max_data_column_sidecar_size` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `config`, `out`.

### Reference

- `lean/Reference/LanternReference/ComputeMaxDataColumnSidecarSize.lean`: `Lantern.Reference.ComputeMaxDataColumnSidecarSize.spec` backed by `ImportedEthLib` (`EthLib.Consensus.DataAvailability.Column.computeMaxDataColumnSidecarSize`, `EthLib.Consensus.Config.MAX_BLOBS_PER_BLOCK_ELECTRA`, `EthLib.Consensus.Config.BLOB_SCHEDULE`, `EthLib.Consensus.Preset.FIELD_ELEMENTS_PER_CELL = 64`), with `Lantern.Reference.ComputeMaxDataColumnSidecarSize.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_compute_max_data_column_sidecar_size.Equal`): `Lantern.X86_64.lantern_compute_max_data_column_sidecar_size.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 272`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_compute_max_data_column_sidecar_size.Equal`): `Lantern.ARM64.lantern_compute_max_data_column_sidecar_size.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 208`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_compute_max_data_column_sidecar_size.Equal`): `Lantern.RISCV64.lantern_compute_max_data_column_sidecar_size.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 240`, `stackBound = 0`).

## Function `lantern_compute_enr_fork_id`

The SSZ bytes of the `ENRForkID` of the ENR `eth2` key: fork_digest, next_fork_version and next_fork_epoch at current_epoch.

### Signature

```
lantern_compute_enr_fork_id(genesis_validators_root, current_epoch, config, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `genesis_validators_root` | input | Root |
| `current_epoch` | input | u64: the epoch of the wall clock |
| `config` | input | `Config` |
| `scratch` | scratch | `Scratch` |
| `out` | output | 16 bytes: the SSZ of `ENRForkID` |

### Returns

- `LANTERN_OK`: `out` holds the value.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` has fewer than `LANTERN_SCRATCH_FIXED` bytes.

### Caller must

- The values of `config` are those of [Type Config](helpers.md#type-config); `NUMBER_OF_COLUMNS` is a preset value.

### Function does

- fork_digest is lantern_compute_fork_digest(genesis_validators_root, current_epoch).
- next_fork_epoch is the least epoch after current_epoch of the forks from altair up to the object's fork, a fork epoch of `FAR_FUTURE_EPOCH` left out; fulu adds each `BLOB_SCHEDULE` epoch from `FULU_FORK_EPOCH` on, the BPO forks. With none, it is `FAR_FUTURE_EPOCH`.
- next_fork_version is lantern_compute_fork_version(next_fork_epoch), or lantern_compute_fork_version(current_epoch) when next_fork_epoch is `FAR_FUTURE_EPOCH`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_compute_enr_fork_id` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_compute_enr_fork_id` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `genesis_validators_root`, `current_epoch`, `config`, `scratch`, `out`.

## Function `lantern_compute_next_fork_digest`

The value of the ENR `nfd` key: lantern_compute_fork_digest at the next_fork_epoch of lantern_compute_enr_fork_id, or 4 zero bytes when that is `FAR_FUTURE_EPOCH`.

### Signature

```
lantern_compute_next_fork_digest(genesis_validators_root, current_epoch, config, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `genesis_validators_root` | input | Bytes32 |
| `current_epoch` | input | u64 |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | `ForkDigest`: 4 bytes |

### Returns

- `LANTERN_OK`: `out` holds the 4 bytes.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` has fewer than `LANTERN_SCRATCH_FIXED` bytes.

### Caller must

- The values of `config` are those of [Type Config](helpers.md#type-config); `NUMBER_OF_COLUMNS` is a preset value.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_compute_next_fork_digest` in the object of fulu and gloas, with `_` before it on macOS; `lantern_compute_next_fork_digest` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `genesis_validators_root`, `current_epoch`, `config`, `scratch`, `out`.

## Function `lantern_gossip_topic`

The topic string `/eth2/` + the lowercase hex of fork_digest + `/` + the name + `/ssz_snappy`, the name with `_` and subnet_id in decimal for a subnet topic.

### Signature

```
lantern_gossip_topic(topic, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `topic` | input | `GossipTopic` |
| `out` | output | `ByteList`, its `size` set by the caller |

### Returns

- `LANTERN_OK`: `out` holds the string.
- `LANTERN_BUFFER_TOO_SMALL`: `out` has room for fewer bytes than the string.
- `LANTERN_INVALID_TOPIC`: `topic.name` is not a `GOSSIP_*` name.

### Function does

- Ignores `subnet_id` for a topic with no subnet.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_gossip_topic`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `topic`, `out`.

## Function `lantern_gossip_topic_parse`

The `GossipTopic` of a topic string that lantern_gossip_topic gives.

### Signature

```
lantern_gossip_topic_parse(string, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `string` | input | `ByteList` |
| `out` | output | `GossipTopic` |

### Returns

- `LANTERN_OK`: `out` holds the topic.
- `LANTERN_INVALID_TOPIC`: the string is not `/eth2/`, 8 lowercase hex digits, `/`, a name of a `GOSSIP_*` topic, `/ssz_snappy`; or a subnet number has a leading zero, is empty or does not fit in a u64. Nothing is written.

### Function does

- Gives exactly the strings lantern_gossip_topic writes, so that topic and string map one to one.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 40 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_gossip_topic_parse`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `string`, `out`.

## Function `lantern_compute_message_id`

The 20 byte message-id of a gossip message.

### Signature

```
lantern_compute_message_id(topic, data, config, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `topic` | input | `ByteList`: the message's topic string |
| `data` | input | `ByteList`: the message's data |
| `config` | input | `Config` |
| `scratch` | scratch | `Scratch` |
| `out` | output | 20 bytes |

### Returns

- `LANTERN_OK`: `out` holds the message-id.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` has fewer than 64 + the topic's bytes + n bytes, n the larger of the data's bytes and the length in its Snappy header when that length is at most `MAX_PAYLOAD_SIZE`.

### Caller must

- The values of `config` are those of [Type Config](helpers.md#type-config); `NUMBER_OF_COLUMNS` is a preset value.

### Function does

- When data has a valid Snappy block decompression: the first 20 bytes of sha256(`MESSAGE_DOMAIN_VALID_SNAPPY` + the decompressed bytes). Otherwise: of sha256(`MESSAGE_DOMAIN_INVALID_SNAPPY` + data).
- Altair and later put uint_to_bytes(len(topic)) + topic after the domain, as altair p2p-interface.md says.
- A valid decompression is one that `snappy_uncompress` of asm-snappy accepts with a length of at most `MAX_PAYLOAD_SIZE`. The spec states no bound; a message above it fails the gossip size limits.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 144 bytes on ARM64, 144 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_compute_message_id` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_compute_message_id` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `topic`, `data`, `config`, `scratch`, `out`.

## Function `lantern_seen_size`

The bytes of a `Seen` with the capacities of room.

### Signature

```
lantern_seen_size(room, size) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `room` | input | [`SeenRoom`](#type-seenroom) |
| `size` | output | u64 |

### Returns

- `LANTERN_OK`: `size` holds `SEEN_FIXED` + the bytes of the `index` + `room.keys` * `SeenKey__mem` + `room.bits` * `SeenBits__mem` + `room.blocks` * `SeenBlock__mem` + `room.roots` * `SeenRoot__mem` + `room.header_bytes`.
- `LANTERN_INVALID_OVERFLOW`: `room.keys` is `SEEN_KEYS_MAX` or more, or the size does not fit in a u64. The eight output bytes remain unchanged.

### Caller must

- Supply an 8-byte aligned readable 40-byte `room` and an 8-byte aligned writable 8-byte `size`. The accessible extents are established by the caller. All five input words and the original output bytes may be arbitrary.
- Keep the complete output extent disjoint from the input, the leaf's stack and the loaded instructions and constants. Protect both borrowed regions for the duration of the call.
- Return through the target's core calling convention. Establish the required CPU features, stack, permissions and immutable instruction mapping before entry.
- Treat the room values, layout addresses and sizes as public. The caller controls when it invokes sizing and how it releases the result.

### Function does

- Reads the room as five little-endian u64 fields. The index starts with one slot and doubles until its slot count reaches twice the key capacity. The index reserves four bytes per slot rounded up to a whole eight-byte word.
- Computes the exact total in the Returns section across the full u64 input domain. The header part is last and may have an arbitrary byte extent. Each part starts at an aligned offset.
- Writes precisely the output word on success and makes no writes on overflow. The result and architectural execution trace depend on the public room values and buffer addresses.
- Uses the same input layout at application startup and growth, in Seen initialization, and for the temporary Seen created by node work. Startup copies the fixed room from `include/app.inc` and consumes its guaranteed successful result of 26,935,408 bytes. Growth and node work check status before consuming the output. Initialization maps a sizing failure to `LANTERN_BUFFER_TOO_SMALL` before reading the output.

### Function never

- Reads previous output bytes or modifies the input.
- Calls another function, allocates, or makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.
- The index loop doubles a slot count at most 32 times before reaching twice the admitted key capacity.
- Sizing has no scratch or resource context. It reads only the five room words and, on x86-64, the ABI return slot.
- Architectural trace coverage uses the models' memory, status and retired PC observations. It assumes the hardware executes the instructions in the documented target profiles. Microarchitectural timing is outside that observation model.

### ABI

- Role: L0.
- Symbol: `lantern_seen_size`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `room`, `size`.

### Reference

- [Lantern.Reference.SeenSize.spec](../../lean/Reference/LanternReference/SeenSize.lean) defines the fixed-layout pointer ABI. Pinned EthLib supplies [consensus Seen](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Gossip/Seen.lean#L35), [little-endian decoding](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/ByteOrder.lean#L71), and [checked u64 arithmetic](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Uint64.lean). The storage index, strides and bounds come from this document's Seen and SeenRoom layouts.

### Proofs

For each expected statement below, `equal` proves that an admitted call to `lantern_seen_size` executes the bound instruction image through return and implements [the Seen sizing specification](../../lean/Reference/LanternReference/SeenSize.lean). This covers every value of the five room words under the documented pointer ABI and each machine's entry, memory mapping, and ISA conditions. The companion proofs cover non-vacuity and equality of the retired instruction PCs and architectural access traces when the public inputs agree.

| ISA | Expected Lean statement | Instruction bound | Own stack bytes |
|---|---|---:|---:|
| x86-64 | [Expected statement](../../tests/runner/lean/Registered/X86_64/lantern_seen_size/Statement.lean) | 170 | 8 |
| ARM64 | [Expected statement](../../tests/runner/lean/Registered/ARM64/lantern_seen_size/Statement.lean) | 166 | 0 |
| RISC-V | [Expected statement](../../tests/runner/lean/Registered/RISCV64/lantern_seen_size/Statement.lean) | 140 | 0 |

- The x86-64 proof uses the SysV AMD64 core entry convention, including the readable canonical return address on the aligned stack and a clear direction flag. It checks preservation of XMM, MXCSR, and MMX state. The x86lean state omits the x87 control word and upper YMM/ZMM lanes.
- The ARM64 proof uses the AAPCS64 core entry convention with aligned SP and the modeled link-register return. It checks preservation of the full SIMD register file and FPSR. The ARM model omits FPCR and SVE state.
- The RISC-V proof uses LP64D with an aligned stack, an even return address, and the scalar RV64 Sail machine-mode board. Sail fetches the relocated code at a four-byte aligned address. The admitted code, readable bytes and stack placement use scalar RAM in `[0x80000000, 0x100000000)`. The return proof preserves the modeled floating-point registers and FCSR. Linux ELF bytes are checked against that proof image and tested through QEMU or mapped execution. Linux's loader, user-mode virtual memory and OS state lie outside the Sail admission theorem.

The instruction images bind both presets. The linked checker resolves each final symbol address and verifies the instruction bytes and direct caller targets for the applicable ELF, PE, and Mach-O variants. It records the linked and modeled entries and can emit a Lean certificate of admission at those entries with `--placement-proof`. [x86-64 image](../../lean/Models/LanternModels/X86_64/lantern_seen_sizeImage.lean), [ARM64 image](../../lean/Models/LanternModels/ARM64/lantern_seen_sizeImage.lean), [RISC-V image](../../lean/Models/LanternModels/RISCV64/lantern_seen_sizeImage.lean), [linked checker](../../tests/runner/check_seen_size_linked.py).

For either preset, the non-vacuity theorems construct an admitted state for every placement in the corresponding range.

| ISA | Witness placement range |
|---|---|
| x86-64 | Entry at or above `0x4000`, with the 149-byte image in the lower canonical half |
| ARM64 | Four-byte-aligned entry at or above `0x4000`, with all 160 image bytes in the 64-bit address space |
| RISC-V | Four-byte-aligned entry translated by adding `0x80000000` to the zero-based ELF symbol address. The 256-byte region from this entry fits in scalar Sail RAM, including space for the aligned witness data, stack pointer, and return PC. |

The modeled entry is the linked virtual address on x86-64 and ARM64. The witnesses construct data, stack, and return state for these link-time placements. The runtime admission conditions still apply at the actual execution address.

## Function `lantern_seen_init`

An empty `Seen`: the spec's `Seen` with every set and dict empty, as the test helper `get_seen` makes it.

### Signature

```
lantern_seen_init(room, seen) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `room` | input | `SeenRoom` |
| `seen` | output | `Seen`, its `size` set by the caller |

### Caller must

- Provide 40 stable readable bytes for `room`. The five capacities can be any u64 values.
- Independently establish the extent of `seen`, which must contain at least eight bytes. Write that exact byte count into its first little-endian u64. Give the function exclusive access to the writable extent and read access to the size word. All other initial bytes may be arbitrary.
- Align the pointers to eight bytes and ensure the two ranges fit in the address space and are disjoint. The size need not be a multiple of eight.
- Establish the core entry, stack, image and return conditions for the target.

### Returns

- `LANTERN_BUFFER_TOO_SMALL` if the key capacity is at least 2³¹, the required size exceeds u64 or the output is too short. The entire output is preserved.
- `LANTERN_OK` otherwise. The output represents an empty `Seen`.

### Function does

- Computes the offsets and total size using the same checked layout as [Seen sizing](#function-lantern_seen_size). Validates the request before the first write.
- Preserves the size word. Writes the part offsets and index slot count, sets the entry counts and header byte count to zero and clears every byte from offset 112 to the end of the supplied extent. This includes spare capacity and any partial final word.

### Function never

- Reads any previous output bytes beyond the size word or modifies the input.
- Calls another function or the OS, retains pointers or publishes external effects.

### Limits

The leaf uses eight bytes of stack on x86-64 including the return address, and zero on ARM64 and RISC-V. Let `L` be the base-two logarithm of the index slot count, `B = max(size - 112, 0)` and `W = floor(B/8) + (B mod 8)`. The instruction bounds are `64 + 4L + B` on x86-64, `69 + 4L + 4W` on ARM64 and `69 + 3L + 4W` on RISC-V. The x86-64 bound counts each byte iteration of the repeated store.

### ABI

- Role L0 with core arguments `room` and `seen` in that order and a status return.
- The symbol is `lantern_seen_init`, or `lx_lantern_seen_init` for the accelerated copy, with the platform prefix on macOS.

### Reference

The [initializer contract](../../lean/Reference/LanternReference/SeenInit.lean) relates the storage layout to every field of the pinned [EthLib Seen](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Gossip/Seen.lean#L35) and uses the [checked size reference](../../lean/Reference/LanternReference/SeenSize.lean). The five capacities, output extent and addresses are public.

### Proofs

- The expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_seen_init/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_seen_init/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_seen_init/Statement.lean) cover equality, capacity, preservation, non-vacuity, effects, the ABI, bounds and the control and memory traces.
- The [linked checker](../../tests/runner/check_seen_init_linked.py) checks the full image, resolves local RISC-V transfers and binds the argument setup, destination and status branch of each call in `lantern_node_run`, `lantern_seen_copy` and `lantern_app_start`. The loader must preserve those bytes and transfers. Each caller remains responsible for the buffer conditions.
- The RISC-V Sail proof uses scalar board RAM for code and data. The ABI harness supplements the modeled state with x87 control word and ARM64 FPCR checks. The traces make no hardware timing claim.

### Test vectors

The [generator](../../tests/generator/seen_init.py) covers 2,775 cases including sizing overflow, short and exact buffers, spare capacity and partial words. The [reference runner](../../tests/runner/lean/SeenInitVectors.lean) checks status, size and header layout. The [binary harness](../../tests/runner/seen_init.c) checks the ABI and compares full guarded pages.

### Performance

The leaf computes the offsets once and removes the call and stack frame. The table gives median nanoseconds per call with observed ranges over 12 warmed pairs in alternating order on Linux x86-64, core 12. Each sample used 500,000 calls except the 30,784-byte case, which used 25,000. Both implementations produced identical output and status on these inputs.

| Capacities in room order | Bytes | Previous | Leaf |
|---|---|---|---|
| 0, 0, 0, 0, 0 | 120 | 4.016 (4.010–4.312) | 2.896 (2.873–2.901) |
| 1, 0, 0, 1, 0 | 153 | 4.244 (4.238–4.250) | 3.024 (3.019–3.029) |
| 16, 2, 8, 64, 1 | 1,968 | 15.437 (15.385–15.452) | 13.957 (13.949–13.992) |
| 256, 32, 128, 64, 8 | 30,784 | 95.618 (95.341–95.817) | 93.649 (93.572–93.766) |
| 16, 0, 0, 0, 0 | 16 | 3.178 (3.163–3.263) | 2.430 (2.418–2.434) |
| 0, u64 maximum, 0, 0, 0 | 128 | 2.430 (2.057–2.434) | 1.308 (1.307–1.312) |

## Function `lantern_seen_copy`

Copies seen into out with the capacities of room: the resize function of `Seen` (ARCHITECTURE.md section 6).

### Signature

```
lantern_seen_copy(seen, room, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `seen` | input | [`Seen`](#type-seen) |
| `room` | input | [`SeenRoom`](#type-seenroom) |
| `out` | output | [`Seen`](#type-seen), its `size` set by the caller |

### Returns

- `LANTERN_OK`: `out` holds the entries of seen, and the `index` of its keys (lantern_seen_index).
- `LANTERN_BUFFER_TOO_SMALL`: `out` is below lantern_seen_size of room, or a capacity is below what seen holds.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_seen_copy`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `seen`, `room`, `out`.

## Function `lantern_seen_add_block`

Records root as a block of `store.blocks` with no post-state, with its payload status and slot: a block that failed its state transition, or waits to be imported.

### Signature

```
lantern_seen_add_block(seen, root, payload_status, slot) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `seen` | state | `Seen` |
| `root` | input | Root |
| `payload_status` | input | u64: `PAYLOAD_STATUS_*`; `NOT_VALIDATED` when the execution engine has given no answer |
| `slot` | input | u64: the block's slot |

### Caller must

- Supply eight-byte-aligned pointers. Keep the 32-byte root and the two input words readable and separate from the entire `Seen` allocation.
- Supply a readable `Seen` with aligned block and root offsets. The block region starts at or after the 112-byte header and ends at the root offset within the allocation. Its live count must fit in complete 48-byte rows.
- Allow writes to the payload and slot of the matching row. For an insertion, allow writes to the new row and block count.

### Function does

- Looks up all 32 root bytes with `lantern_seen_find_block`. On a hit, updates only the payload and slot, even if the region is full.
- On a miss, appends a row and increments the count if at least 48 bytes remain. A partial row supplies no capacity.

### Returns

- `LANTERN_OK`: root is in `seen.blocks` with payload_status and slot; a root already there takes the new status and slot.
- `LANTERN_BUFFER_TOO_SMALL`: the root is absent and `blocks` is full. Nothing is changed.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_seen_add_block`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `seen`, `root`, `payload_status`, `slot`.

### Proofs

The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_seen_add_block/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_seen_add_block/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_seen_add_block/Statement.lean) cover the [update and insertion rules](../../lean/Reference/LanternReference/SeenAddBlock.lean), rollback and the call to `lantern_seen_find_block`. The full stack bounds including the lookup are 120, 112 and 112 bytes respectively.

The caller establishes the allocation bounds and permissions above and keeps the state exclusively writable during the call. The lookup inputs are public. The trace claims compare data accesses and instruction addresses under the registered public input conditions. The caller controls invocation timing and disclosure of results.

## Function `lantern_seen_restore`

Gives the parts of a `Seen` back the counts they had.

### Signature

```
lantern_seen_restore(seen, counts) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `seen` | state | [`Seen`](#type-seen) |
| `counts` | input | 6 u64: the counts of `keys`, `bits` and `blocks`, the count of `headers`, `header_bytes`, the count of `roots` |

### Returns

- `LANTERN_OK`, always.

### Caller must

- Pass counts read from seen before entries were added, with seen changed since only by entries added at the end of its parts.

### Function does

- Sets each part's count, and `header_bytes`, to the one in counts.
- Zeroes the bytes of each part after its entries, so seen's bytes are those it had when the counts were read.
- After it removed keys: the `index` of the keys left (lantern_seen_index).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_seen_restore`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `seen`, `counts`.

## Function `lantern_seen_prune`

Drops from seen the entries of past epochs and slots: the bound on the size of `Seen` that the spec's sets lack.

### Signature

```
lantern_seen_prune(seen, store) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `seen` | state | [`Seen`](#type-seen) |
| `store` | input | [`Store`](fork-choice.md#type-store) |

### Returns

- `LANTERN_OK`, always: seen holds the entries the rules keep, in their order; each part keeps its offset and capacity.

### Caller must

- Validate no later message at a `current_time_ms` before `store.time_ms`.
- Pass a store whose `time_ms` and finalized epoch never go back between calls.

### Function does

- With s the current slot of `store.time_ms` (0 before genesis) and f the first slot of the store's finalized epoch:
  - drops a `SEEN_ATTESTATION` or `SEEN_AGGREGATOR_EPOCH` key, and a `SEEN_AGGREGATE` entry of `bits`, whose epoch is below e - (`SEEN_EPOCHS` - 1), with e the epoch of s (0 below 0): it keeps the epoch keys of `SEEN_EPOCHS` (4) epochs, the current one included, as Lighthouse does;
  - drops a `SEEN_PROPOSER_SLOT`, `SEEN_DATA_COLUMN` or `SEEN_BLOB_SIDECAR` key whose slot is f or below;
  - drops a `SEEN_SYNC_CONTRIBUTION`, `SEEN_SYNC_MESSAGE` or `SEEN_PAYLOAD_ATTESTATION` key, and a `SEEN_CONTRIBUTION` entry of `bits`, whose slot is below s - 1;
  - drops a `SEEN_ROOT_BID_COUNT`, `SEEN_ROOT_BEST_BID` or `SEEN_ROOT_PREFERENCES` entry of `roots` whose `keep` is below s - 1;
  - drops a `SEEN_ROOT_COLUMN` or `SEEN_ROOT_ENVELOPE` entry whose `keep` is below f and whose `root` is neither the root of a node of the store nor a root of `blocks`;
  - drops a `SEEN_ROOT_PAYLOAD` entry whose `keep` is below f and whose `hash` is neither the `block_hash` nor the `parent_block_hash` of a node of the store;
  - keeps the keys by validator index (`SEEN_VOLUNTARY_EXIT`, `SEEN_PROPOSER_SLASHING`, `SEEN_ATTESTER_SLASHING`, `SEEN_BLS_CHANGE`), `blocks` and `headers`.
- Moves the entries kept down over the dropped ones, zeroes the bytes after them, and makes the `index` of the keys kept (lantern_seen_index).
- A message of a dropped key gets the result of the spec's other checks: the validation of these topics makes its time checks before its seen check (the validation functions below, Function does). A message whose time checks hold has an epoch or slot the kept entries cover.
- Gloas: is_current_slot holds for no slot below s - 1, nor is_current_or_next_slot, so no bid of a dropped entry's slot, and no bid that reads dropped preferences, gets past its time check; is_past_slot holds for the preferences message of such a slot. A message of a dropped column or envelope key gets [IGNORE]: its block is not in `store.blocks`, and the column validation checks its block first. A bid whose parent block hash is a dropped payload's gets [IGNORE] from is_bid_compatible_with_head, as no node of the store has that hash, and the checks between are [IGNORE] checks.
- The epochs kept hold the current and previous epoch of is_current_or_previous_epoch, the slots of is_within_slot_range with `ATTESTATION_PROPAGATION_SLOT_RANGE`, both with `MAXIMUM_GOSSIP_CLOCK_DISPARITY`, and the epochs lantern_node_liveness reads.
- Reads the config values of the store's copy.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 176 bytes on x86-64 (return address included), 176 bytes on ARM64, 176 bytes on RISC-V.
- Time: the entries of `keys`, `bits` and `roots`, then the `index`; a `roots` entry below f, the nodes of the store and the entries of `blocks`.

### ABI

- Role: L0.
- Symbol: `lantern_seen_prune`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `seen`, `store`.

## Function `lantern_seen_floors`

Computes the three lower bounds used by `lantern_seen_prune`.

### Signature

```
lantern_seen_floors(time_view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `time_view` | input | 416-byte view starting at `Store.time_ms` |
| `out` | output | 24 bytes for three little-endian u64 values |

### Returns

- `LANTERN_OK` after writing all three bounds.

### Caller must

- Pass eight-byte-aligned pointers and establish the two extents independently. Keep the regions disjoint and live until return. Keep the input stable and provide exclusive write access to the output.
- Supply the time, genesis time, finalized epoch and slot duration of one [Store](fork-choice.md#type-store) at offsets 0, 8, 56 and 408 of the view, respectively. The times and duration are in milliseconds. Use the build's preset.

### Function does

- Computes the current slot from elapsed time divided by slot duration, rounding down. Before genesis or with a zero duration it uses slot zero.
- Writes the current epoch minus three and the current slot minus one at offsets 0 and 8 of `out`, clamping each subtraction at zero.
- Writes the start slot of the finalized epoch at offset 16, using the maximum u64 if the multiplication overflows.

### Function never

- Calls another function, retains a pointer or returns `BUFFER_TOO_SMALL`.

### Effects

- No external effects.

### Limits

- At most 900 instructions on x86-64 and 800 on ARM64 and RISC-V.
- Stack of its own is 8 bytes on x86-64 including the return address and zero bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_seen_floors`, local to its object.
- Pass pointers in signature order using the section 6 core ABI. Return status in rax, x0 or a0.
- x86-64 changes rax, rcx, rdx, r8 through r10 and flags. ARM64 changes x0, x9 through x14 and flags. RISC-V changes a0 and t0 through t5.

### Reference

- [SeenFloors.spec](../../lean/Reference/LanternReference/SeenFloors.lean) uses the pinned ETHLIB [Store.getCurrentSlot](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/ForkChoice/Store.lean) and [computeEpochAtSlot and computeStartSlotAtEpoch](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Time.lean). The retention windows are those of `lantern_seen_prune`.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_seen_floors/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_seen_floors/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_seen_floors/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The isolated proof assumes the listed entry conditions and a loader preserving the checked code and execution profile. The four input words, addresses and preset are public. The caller controls preparation, invocation timing and use of the result.
- [Linked checks](../../tests/runner/check_seen_floors_linked.py) cover the call from `lantern_seen_prune`, the argument setup and all three output loads. [Vectors](../../tests/runner/seen_floors.c) cover both presets, the epoch and slot boundaries, times before genesis, zero durations and finalized-slot overflow.

## Function `lantern_seen_known`

Searches the two sets of roots or hashes used to keep a [SeenRoot](#type-seenroot) below the finalized slot.

### Signature

```
lantern_seen_known(table, query, second, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | First 32-byte key in the combined search, equal to `second` if the first range is empty |
| `query` | input | A 32-byte key followed by four u64 words giving total row count, first stride, split index and second stride |
| `second` | input | First 32-byte key of the second range |
| `out` | output | One u64 index |

### Returns

- `OK` for every valid call.

### Caller must

- Supply 8-byte aligned buffers. The split index is the first range's count and cannot exceed the total count. Each stride is a multiple of eight and at least 32 for a nonempty range.
- Establish the readable extent of the query and every 32-byte key independently. Keep them stable and separate from the writable output during the call.

### Function does

- Writes the first matching index across both ranges starting at zero, or 2^64 − 1 for no match. A match in either range means the entry is known.
- For a column or envelope, `lantern_seen_prune` supplies the root and the root fields of the store nodes followed by those of the [SeenBlock](#type-seenblock) entries.
- For a payload, the caller supplies the hash and the `block_hash` fields of the store nodes followed by their `parent_block_hash` fields.

### Function never

- Writes outside the output word.
- Calls another function or the OS.

### Limits

- Uses 8 bytes of stack on x86-64 for the return address and none on ARM64 or RISC-V.
- Reads at most the total number of keys.

### ABI

- Role: L0.
- Symbol: `lantern_seen_known`, local to its object.
- Convention: section 6 core ABI.
- Takes `table`, `query`, `second` and `out` in that order.

### Reference

- [SeenKnown.spec](../../lean/Reference/LanternReference/SeenKnown.lean) compares the ETHLIB roots in the two public ranges in order.

### Proofs

- `equal` proves the lookup, memory access bounds, return convention and step bound.
- `publicTrace` and `controlTrace` prove the public observations and instruction path agree for equal public inputs.
- `nonVacuity` exhibits an admissible call.
- The expected statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_seen_known/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_seen_known/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_seen_known/Statement.lean).

## Function `lantern_validate_beacon_block_gossip`

The spec's validate_beacon_block_gossip for one message of `beacon_block`.

### Signature

```
lantern_validate_beacon_block_gossip(seen, store, signed_beacon_block, current_time_ms, head_state, proposer_state, scratch, result) -> status                (phase0, altair, capella and later)
lantern_validate_beacon_block_gossip(seen, store, signed_beacon_block, current_time_ms, head_state, proposer_state, justified_state, scratch, result) -> status   (bellatrix)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `seen` | state | [`Seen`](#type-seen) |
| `store` | input | [`Store`](fork-choice.md#type-store) |
| `signed_beacon_block` | input | `SignedBeaconBlock` of the fork |
| `current_time_ms` | input | u64 |
| `head_state` | input | `BeaconState`: `store.block_states[get_head(store).root]` |
| `proposer_state` | input | `BeaconState`: a copy of `store.block_states` of the message's parent block after process_slots to the message's slot; read only when the parent is a node of the store and the message's slot is after the parent's |
| `justified_state` | input | `BeaconState`: `store.block_states[store.justified_checkpoint.root]`; bellatrix only |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID` when every check holds and seen holds the message, `LANTERN_GOSSIP_IGNORE` or `LANTERN_GOSSIP_REJECT` for the first failed check of the spec, or the code of a spec failure that raises another exception (then the spec gives no answer for gossip). Only `LANTERN_VALID` changes seen.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short, or a part of seen is full when every check held. Nothing is changed: the caller grows seen with lantern_seen_copy and calls again.

### Caller must

- Pass the head state and the proposer state of the spec's steps. The spec copies `store.block_states[block.parent_root]` and runs process_slots on it; the caller does that once for each parent and slot.

### Function does

- Makes the checks in spec order, and writes to seen only after the last one: "If the result is `valid`, update the store as the validation function would".
- compute_time_at_slot_ms gives UINT64_MAX when the time does not fit in a u64, so such a slot is in the future; is_future_epoch is true when current_time_ms + `MAXIMUM_GOSSIP_CLOCK_DISPARITY` is before the genesis time, where the spec's subtraction raises.
- `beacon_block`, a parent with no post-state: phase0 and altair give `LANTERN_GOSSIP_REJECT`. Bellatrix decides by is_execution_enabled(justified_state, block.body), then the parent's payload status. Capella and later decide by the parent's payload status.
- `beacon_block`, bellatrix: the payload timestamp check and the `INVALIDATED` parent check run only when is_execution_enabled(head_state, block.body) holds. Capella and later run them always.
- `beacon_block`, the commitment limit: `MAX_BLOBS_PER_BLOCK` (deneb), `MAX_BLOBS_PER_BLOCK_ELECTRA` (electra), the `max_blobs_per_block` of get_blob_parameters at the block's epoch (fulu).
- `beacon_block`, gloas: the block carries a bid, not a payload. The checks of the gloas spec replace those of the payload and the commitments: verify_block_body_operation_limits and verify_execution_requests_limits before the parent checks; a full parent (the bid's `parent_block_hash` is the parent's bid `block_hash`) whose payload is not verified gives [IGNORE]; the bid holds at most the `max_blobs_per_block` of get_blob_parameters at the block's epoch; the bid's `parent_block_root` is the block's parent; a parent that is not full gives [REJECT] unless the bid's `parent_block_hash` is the `latest_block_hash` of proposer_state.
- Reads the config values of the store's copy.

### Function never

- Keeps a pointer after it returns.

### Limits

- Stack of its own, phase0 to fulu: 320 bytes on x86-64 (return address included), 304 bytes on ARM64, 304 bytes on RISC-V.
- Stack of its own, gloas: 304 bytes on x86-64 (return address included), 288 bytes on ARM64, 288 bytes on RISC-V.
- Scratch, fulu and gloas: S(0), with n the validator count of head_state.
- Scratch, phase0 to electra: S(2), with n the validator count of proposer_state: get_beacon_proposer_index.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_validate_beacon_block_gossip` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_validate_beacon_block_gossip` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- An argument after the sixth is on the stack on x86-64, as the core ABI says.
- Argument order: `seen`, `store`, `signed_beacon_block`, `current_time_ms`, `head_state`, `proposer_state`, `scratch`, `result` in phase0, altair, capella and later; bellatrix adds `justified_state` after `proposer_state`.

## Function `lantern_validate_blinded_block_gossip`

The spec's validate_blinded_block_gossip for one message of `beacon_block`.

### Signature

```
lantern_validate_blinded_block_gossip(seen, store, signed_blinded_beacon_block, current_time_ms, head_state, proposer_state, scratch, result) -> status                (phase0, altair, capella and later)
lantern_validate_blinded_block_gossip(seen, store, signed_blinded_beacon_block, current_time_ms, head_state, proposer_state, justified_state, scratch, result) -> status   (bellatrix)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `seen` | state | [`Seen`](#type-seen) |
| `store` | input | [`Store`](fork-choice.md#type-store) |
| `signed_blinded_beacon_block` | input | `SignedBlindedBeaconBlock` of the fork |
| `current_time_ms` | input | u64 |
| `head_state` | input | `BeaconState`: `store.block_states[get_head(store).root]` |
| `proposer_state` | input | `BeaconState`: a copy of `store.block_states` of the message's parent block after process_slots to the message's slot; read only when the parent is a node of the store and the message's slot is after the parent's |
| `justified_state` | input | `BeaconState`: `store.block_states[store.justified_checkpoint.root]`; bellatrix only |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID` when every check holds and seen holds the message, `LANTERN_GOSSIP_IGNORE` or `LANTERN_GOSSIP_REJECT` for the first failed check of the spec, or the code of a spec failure that raises another exception (then the spec gives no answer for gossip). Only `LANTERN_VALID` changes seen.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short, or a part of seen is full when every check held. Nothing is changed: the caller grows seen with lantern_seen_copy and calls again.

### Caller must

- Pass the head state and the proposer state of the spec's steps. The spec copies `store.block_states[block.parent_root]` and runs process_slots on it; the caller does that once for each parent and slot.

### Function does

- Makes the checks in spec order, and writes to seen only after the last one: "If the result is `valid`, update the store as the validation function would".
- compute_time_at_slot_ms gives UINT64_MAX when the time does not fit in a u64, so such a slot is in the future; is_future_epoch is true when current_time_ms + `MAXIMUM_GOSSIP_CLOCK_DISPARITY` is before the genesis time, where the spec's subtraction raises.
- `beacon_block`, a parent with no post-state: phase0 and altair give `LANTERN_GOSSIP_REJECT`. Bellatrix decides by is_execution_enabled(justified_state, block.body), then the parent's payload status. Capella and later decide by the parent's payload status.
- `beacon_block`, bellatrix: the payload timestamp check and the `INVALIDATED` parent check run only when is_execution_enabled(head_state, block.body) holds. Capella and later run them always.
- The checks of `beacon_block` in the same order on a `SignedBlindedBeaconBlock`: the signature of the hash_tree_root of its `BlindedBeaconBlock` (that of the full block), the timestamp of its `execution_payload_header`, the count of its `blob_kzg_commitments`. Its execution is enabled: a blinded block has a payload. Phase0 and altair have no blinded block: `LANTERN_INVALID_EVENT`.
- `beacon_block`, the commitment limit: `MAX_BLOBS_PER_BLOCK` (deneb), `MAX_BLOBS_PER_BLOCK_ELECTRA` (electra), the `max_blobs_per_block` of get_blob_parameters at the block's epoch (fulu).
- Reads the config values of the store's copy.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 320 bytes on x86-64 (return address included), 304 bytes on ARM64, 304 bytes on RISC-V.
- Scratch, fulu: S(0), with n the validator count of head_state.
- Scratch, phase0 to electra: S(2), with n the validator count of proposer_state: get_beacon_proposer_index.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_validate_blinded_block_gossip` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_validate_blinded_block_gossip` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- An argument after the sixth is on the stack on x86-64, as the core ABI says.
- Argument order: `seen`, `store`, `signed_blinded_beacon_block`, `current_time_ms`, `head_state`, `proposer_state`, `scratch`, `result` in phase0, altair, capella and later; bellatrix adds `justified_state` after `proposer_state`.

## Function `lantern_validate_beacon_aggregate_and_proof_gossip`

The spec's validate_beacon_aggregate_and_proof_gossip for one message of `beacon_aggregate_and_proof`.

### Signature

```
lantern_validate_beacon_aggregate_and_proof_gossip(seen, store, signed_aggregate_and_proof, current_time_ms, head_state, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `seen` | state | [`Seen`](#type-seen) |
| `store` | input | [`Store`](fork-choice.md#type-store) |
| `signed_aggregate_and_proof` | input | `SignedAggregateAndProof` of the fork |
| `current_time_ms` | input | u64 |
| `head_state` | input | `BeaconState`: `store.block_states[get_head(store).root]` |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID` when every check holds and seen holds the message, `LANTERN_GOSSIP_IGNORE` or `LANTERN_GOSSIP_REJECT` for the first failed check of the spec, or the code of a spec failure that raises another exception (then the spec gives no answer for gossip). Only `LANTERN_VALID` changes seen.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short, or a part of seen is full when every check held. Nothing is changed: the caller grows seen with lantern_seen_copy and calls again.

### Caller must

- Pass the head state of the spec's steps.

### Function does

- Makes the checks in spec order, but one: its time checks (from deneb not from a future slot and the current or previous epoch, before deneb the slot range) come first, before the `data.index`, `committee_bits` and seen checks, as in Prysm and Nimbus. So an old message gets [IGNORE] whatever seen holds (lantern_seen_prune); an old one that fails a [REJECT] check the spec makes first gets [IGNORE] where the spec gives [REJECT].
- Writes to seen only after the last check: "If the result is `valid`, update the store as the validation function would".
- compute_time_at_slot_ms gives UINT64_MAX when the time does not fit in a u64, so such a slot is in the future; is_future_epoch is true when current_time_ms + `MAXIMUM_GOSSIP_CLOCK_DISPARITY` is before the genesis time, where the spec's subtraction raises.
- is_non_strict_superset skips a seen bitfield of another length, where the spec's `zip(strict=True)` raises.
- `beacon_attestation_{subnet_id}` and `beacon_aggregate_and_proof`, phase0 to capella: the slot is within `ATTESTATION_PROPAGATION_SLOT_RANGE` of the current slot (is_within_slot_range). Deneb and later: the slot is not in the future and its epoch is the current or previous epoch.
- `beacon_aggregate_and_proof`, phase0 to deneb: the committee index is `data.index`, and `aggregate_data_roots` is keyed by the data root alone. Electra and later key it by the data root and the committee index.
- `beacon_attestation_{subnet_id}` and `beacon_aggregate_and_proof`, gloas: `data.index` is 0 or 1, and `lantern_verify_attestation_payload_status` runs after the finalized checkpoint check. Pass the resolved node, attestation data and an aligned local output word. Read the gossip result from that word. The node supplies `payload_status`.
- `beacon_aggregate_and_proof`: the `SeenBits` entry holds the target epoch in `b`, for lantern_seen_prune; the data root fixes the target epoch, so an entry matches the same messages.
- `beacon_attestation`: the attester's signature check takes the answer of the SigTable of the store's config's PubkeyCache when it holds the same key, signing root and signature (lantern_verify_signed_cached).
- Reads the config values of the store's copy.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 400 bytes on x86-64 (return address included), 384 bytes on ARM64, 384 bytes on RISC-V.
- Scratch: S(10) + `IndexedAttestation__fixed` + 8, with n the validator count of head_state.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_validate_beacon_aggregate_and_proof_gossip` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_validate_beacon_aggregate_and_proof_gossip` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- An argument after the sixth is on the stack on x86-64, as the core ABI says.
- Argument order: `seen`, `store`, `signed_aggregate_and_proof`, `current_time_ms`, `head_state`, `scratch`, `result`.

## Function `lantern_validate_beacon_attestation_gossip`

The spec's validate_beacon_attestation_gossip for one message of `beacon_attestation_{subnet_id}`.

### Signature

```
lantern_validate_beacon_attestation_gossip(seen, store, attestation, current_time_ms, subnet_id, head_state, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `seen` | state | [`Seen`](#type-seen) |
| `store` | input | [`Store`](fork-choice.md#type-store) |
| `attestation` | input | `Attestation` (phase0 to deneb) or `SingleAttestation` (electra and later) |
| `current_time_ms` | input | u64 |
| `subnet_id` | input | u64 |
| `head_state` | input | `BeaconState`: `store.block_states[get_head(store).root]` |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID` when every check holds and seen holds the message, `LANTERN_GOSSIP_IGNORE` or `LANTERN_GOSSIP_REJECT` for the first failed check of the spec, or the code of a spec failure that raises another exception (then the spec gives no answer for gossip). Only `LANTERN_VALID` changes seen.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short, or a part of seen is full when every check held. Nothing is changed: the caller grows seen with lantern_seen_copy and calls again.

### Caller must

- Pass the head state of the spec's steps.

### Function does

- Makes the checks in spec order, but one: from electra its time checks (not from a future slot, the current or previous epoch) come first, before the seen check, as in Prysm and Nimbus; before electra the spec's order has them before the seen check. So an old message gets [IGNORE] whatever seen holds (lantern_seen_prune); an old one that fails a [REJECT] check the spec makes first, such as `data.index` not zero, gets [IGNORE] where the spec gives [REJECT].
- Writes to seen only after the last check: "If the result is `valid`, update the store as the validation function would".
- compute_time_at_slot_ms gives UINT64_MAX when the time does not fit in a u64, so such a slot is in the future; is_future_epoch is true when current_time_ms + `MAXIMUM_GOSSIP_CLOCK_DISPARITY` is before the genesis time, where the spec's subtraction raises.
- `beacon_attestation_{subnet_id}` and `beacon_aggregate_and_proof`, phase0 to capella: the slot is within `ATTESTATION_PROPAGATION_SLOT_RANGE` of the current slot (is_within_slot_range). Deneb and later: the slot is not in the future and its epoch is the current or previous epoch.
- `beacon_attestation_{subnet_id}`, phase0 to deneb: the message is an `Attestation`. It has exactly one aggregation bit set and as many bits as the committee; the participant is the committee member at the set bit, and is_valid_indexed_attestation checks its one signature.
- `beacon_attestation_{subnet_id}` and `beacon_aggregate_and_proof`, gloas: `data.index` is 0 or 1, and `lantern_verify_attestation_payload_status` runs after the finalized checkpoint check. Pass the resolved node, attestation data and an aligned local output word. Read the gossip result from that word. The node supplies `payload_status`.
- Reads the config values of the store's copy.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own, phase0 to deneb: 304 bytes on x86-64 (return address included), 288 bytes on ARM64, 288 bytes on RISC-V.
- Stack of its own, electra to gloas: 288 bytes on x86-64 (return address included), 272 bytes on ARM64, 272 bytes on RISC-V.
- Scratch: S(3), with n the validator count of head_state.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_validate_beacon_attestation_gossip` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_validate_beacon_attestation_gossip` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- An argument after the sixth is on the stack on x86-64, as the core ABI says.
- Argument order: `seen`, `store`, `attestation`, `current_time_ms`, `subnet_id`, `head_state`, `scratch`, `result`.

## Function `lantern_validate_voluntary_exit_gossip`

The spec's validate_voluntary_exit_gossip for one message of `voluntary_exit`.

### Signature

```
lantern_validate_voluntary_exit_gossip(seen, store, signed_voluntary_exit, current_time_ms, head_state, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `seen` | state | [`Seen`](#type-seen) |
| `store` | input | [`Store`](fork-choice.md#type-store) |
| `signed_voluntary_exit` | input | `SignedVoluntaryExit` |
| `current_time_ms` | input | u64 |
| `head_state` | input | `BeaconState`: `store.block_states[get_head(store).root]` |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID` when every check holds and seen holds the message, `LANTERN_GOSSIP_IGNORE` or `LANTERN_GOSSIP_REJECT` for the first failed check of the spec, or the code of a spec failure that raises another exception (then the spec gives no answer for gossip). Only `LANTERN_VALID` changes seen.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short, or a part of seen is full when every check held. Nothing is changed: the caller grows seen with lantern_seen_copy and calls again.

### Caller must

- Pass the head state of the spec's steps.

### Function does

- Makes the checks in spec order, and writes to seen only after the last one: "If the result is `valid`, update the store as the validation function would".
- compute_time_at_slot_ms gives UINT64_MAX when the time does not fit in a u64, so such a slot is in the future; is_future_epoch is true when current_time_ms + `MAXIMUM_GOSSIP_CLOCK_DISPARITY` is before the genesis time, where the spec's subtraction raises.
- `voluntary_exit`, phase0 to capella: the signature domain is get_domain(state, `DOMAIN_VOLUNTARY_EXIT`, voluntary_exit.epoch). Deneb and later use the capella fork version, as process_voluntary_exit does.
- `voluntary_exit`, electra and later: a validator with get_pending_balance_to_withdraw not 0 is ignored, before the signature; a sum past a u64 gives `LANTERN_INVALID_OVERFLOW` in `result`, where the spec raises.
- Reads the config values of the store's copy.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 208 bytes on x86-64 (return address included), 208 bytes on ARM64, 208 bytes on RISC-V.
- Scratch: S(0), with n the validator count of head_state.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_validate_voluntary_exit_gossip` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_validate_voluntary_exit_gossip` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- An argument after the sixth is on the stack on x86-64, as the core ABI says.
- Argument order: `seen`, `store`, `signed_voluntary_exit`, `current_time_ms`, `head_state`, `scratch`, `result`.

## Function `lantern_validate_proposer_slashing_gossip`

The spec's validate_proposer_slashing_gossip for one message of `proposer_slashing`.

### Signature

```
lantern_validate_proposer_slashing_gossip(seen, store, proposer_slashing, head_state, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `seen` | state | [`Seen`](#type-seen) |
| `store` | input | [`Store`](fork-choice.md#type-store) |
| `proposer_slashing` | input | `ProposerSlashing` |
| `head_state` | input | `BeaconState`: `store.block_states[get_head(store).root]` |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID` when every check holds and seen holds the message, `LANTERN_GOSSIP_IGNORE` or `LANTERN_GOSSIP_REJECT` for the first failed check of the spec, or the code of a spec failure that raises another exception (then the spec gives no answer for gossip). Only `LANTERN_VALID` changes seen.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short, or a part of seen is full when every check held. Nothing is changed: the caller grows seen with lantern_seen_copy and calls again.

### Caller must

- Pass the head state of the spec's steps.

### Function does

- Makes the checks in spec order, and writes to seen only after the last one: "If the result is `valid`, update the store as the validation function would".
- Reads the config values of the store's copy.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 176 bytes on x86-64 (return address included), 160 bytes on ARM64, 160 bytes on RISC-V.
- Scratch: S(0), with n the validator count of head_state.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_validate_proposer_slashing_gossip` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_validate_proposer_slashing_gossip` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `seen`, `store`, `proposer_slashing`, `head_state`, `scratch`, `result`.

## Function `lantern_validate_attester_slashing_gossip`

The spec's validate_attester_slashing_gossip for one message of `attester_slashing`.

### Signature

```
lantern_validate_attester_slashing_gossip(seen, store, attester_slashing, head_state, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `seen` | state | [`Seen`](#type-seen) |
| `store` | input | [`Store`](fork-choice.md#type-store) |
| `attester_slashing` | input | `AttesterSlashing` of the fork |
| `head_state` | input | `BeaconState`: `store.block_states[get_head(store).root]` |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID` when every check holds and seen holds the message, `LANTERN_GOSSIP_IGNORE` or `LANTERN_GOSSIP_REJECT` for the first failed check of the spec, or the code of a spec failure that raises another exception (then the spec gives no answer for gossip). Only `LANTERN_VALID` changes seen.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short, or a part of seen is full when every check held. Nothing is changed: the caller grows seen with lantern_seen_copy and calls again.

### Caller must

- Pass the head state of the spec's steps.

### Function does

- Makes the checks in spec order, and writes to seen only after the last one: "If the result is `valid`, update the store as the validation function would".
- The attester slashing intersection works on sorted copies of the two index lists in scratch.
- Reads the config values of the store's copy.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 208 bytes on x86-64 (return address included), 192 bytes on ARM64, 192 bytes on RISC-V.
- Scratch: S(7) + 72 + 8 * (a + b + min(a, b)), a and b the index counts of its two attestations, with n the validator count of head_state.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_validate_attester_slashing_gossip` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_validate_attester_slashing_gossip` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `seen`, `store`, `attester_slashing`, `head_state`, `scratch`, `result`.

## Function `lantern_validate_sync_committee_contribution_and_proof_gossip`

The spec's validate_sync_committee_contribution_and_proof_gossip for one message of `sync_committee_contribution_and_proof`.

### Signature

```
lantern_validate_sync_committee_contribution_and_proof_gossip(seen, store, signed_contribution_and_proof, current_time_ms, head_state, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `seen` | state | [`Seen`](#type-seen) |
| `store` | input | [`Store`](fork-choice.md#type-store) |
| `signed_contribution_and_proof` | input | `SignedContributionAndProof` |
| `current_time_ms` | input | u64 |
| `head_state` | input | `BeaconState`: `store.block_states[get_head(store).root]` |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID` when every check holds and seen holds the message, `LANTERN_GOSSIP_IGNORE` or `LANTERN_GOSSIP_REJECT` for the first failed check of the spec, or the code of a spec failure that raises another exception (then the spec gives no answer for gossip). Only `LANTERN_VALID` changes seen.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short, or a part of seen is full when every check held. Nothing is changed: the caller grows seen with lantern_seen_copy and calls again.

### Caller must

- Pass the head state of the spec's steps.

### Function does

- Makes the checks in spec order, and writes to seen only after the last one: "If the result is `valid`, update the store as the validation function would".
- compute_time_at_slot_ms gives UINT64_MAX when the time does not fit in a u64, so such a slot is in the future; is_future_epoch is true when current_time_ms + `MAXIMUM_GOSSIP_CLOCK_DISPARITY` is before the genesis time, where the spec's subtraction raises.
- is_non_strict_superset skips a seen bitfield of another length, where the spec's `zip(strict=True)` raises.
- Verifies an aggregate signature with `crypto_bls_eth_fast_aggregate_verify` of asm-crypto.
- Reads the config values of the store's copy.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 352 bytes on x86-64 (return address included), 320 bytes on ARM64, 320 bytes on RISC-V.
- Scratch: S(1) + 24 + 48 * `SYNC_COMMITTEE_SIZE` / `SYNC_COMMITTEE_SUBNET_COUNT`, with n the validator count of head_state.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_validate_sync_committee_contribution_and_proof_gossip` in the object of altair to gloas, with `_` before it on macOS; `lantern_validate_sync_committee_contribution_and_proof_gossip` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- An argument after the sixth is on the stack on x86-64, as the core ABI says.
- Argument order: `seen`, `store`, `signed_contribution_and_proof`, `current_time_ms`, `head_state`, `scratch`, `result`.

## Function `lantern_validate_sync_committee_message_gossip`

The spec's validate_sync_committee_message_gossip for one message of `sync_committee_{subnet_id}`.

### Signature

```
lantern_validate_sync_committee_message_gossip(seen, store, sync_committee_message, current_time_ms, subnet_id, head_state, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `seen` | state | [`Seen`](#type-seen) |
| `store` | input | [`Store`](fork-choice.md#type-store) |
| `sync_committee_message` | input | `SyncCommitteeMessage` |
| `current_time_ms` | input | u64 |
| `subnet_id` | input | u64 |
| `head_state` | input | `BeaconState`: `store.block_states[get_head(store).root]` |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID` when every check holds and seen holds the message, `LANTERN_GOSSIP_IGNORE` or `LANTERN_GOSSIP_REJECT` for the first failed check of the spec, or the code of a spec failure that raises another exception (then the spec gives no answer for gossip). Only `LANTERN_VALID` changes seen.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short, or a part of seen is full when every check held. Nothing is changed: the caller grows seen with lantern_seen_copy and calls again.

### Caller must

- Pass the head state of the spec's steps.

### Function does

- Makes the checks in spec order, and writes to seen only after the last one: "If the result is `valid`, update the store as the validation function would".
- compute_time_at_slot_ms gives UINT64_MAX when the time does not fit in a u64, so such a slot is in the future; is_future_epoch is true when current_time_ms + `MAXIMUM_GOSSIP_CLOCK_DISPARITY` is before the genesis time, where the spec's subtraction raises.
- Reads the config values of the store's copy.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 176 bytes on x86-64 (return address included), 144 bytes on ARM64, 144 bytes on RISC-V.
- Scratch: S(0), with n the validator count of head_state.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_validate_sync_committee_message_gossip` in the object of altair to gloas, with `_` before it on macOS; `lantern_validate_sync_committee_message_gossip` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- An argument after the sixth is on the stack on x86-64, as the core ABI says.
- Argument order: `seen`, `store`, `sync_committee_message`, `current_time_ms`, `subnet_id`, `head_state`, `scratch`, `result`.

## Function `lantern_validate_bls_to_execution_change_gossip`

The spec's validate_bls_to_execution_change_gossip for one message of `bls_to_execution_change`.

### Signature

```
lantern_validate_bls_to_execution_change_gossip(seen, store, signed_bls_to_execution_change, current_time_ms, head_state, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `seen` | state | [`Seen`](#type-seen) |
| `store` | input | [`Store`](fork-choice.md#type-store) |
| `signed_bls_to_execution_change` | input | `SignedBLSToExecutionChange` |
| `current_time_ms` | input | u64 |
| `head_state` | input | `BeaconState`: `store.block_states[get_head(store).root]` |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID` when every check holds and seen holds the message, `LANTERN_GOSSIP_IGNORE` or `LANTERN_GOSSIP_REJECT` for the first failed check of the spec, or the code of a spec failure that raises another exception (then the spec gives no answer for gossip). Only `LANTERN_VALID` changes seen.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short, or a part of seen is full when every check held. Nothing is changed: the caller grows seen with lantern_seen_copy and calls again.

### Caller must

- Pass the head state of the spec's steps.

### Function does

- Makes the checks in spec order, and writes to seen only after the last one: "If the result is `valid`, update the store as the validation function would".
- compute_time_at_slot_ms gives UINT64_MAX when the time does not fit in a u64, so such a slot is in the future; is_future_epoch is true when current_time_ms + `MAXIMUM_GOSSIP_CLOCK_DISPARITY` is before the genesis time, where the spec's subtraction raises.
- Reads the config values of the store's copy.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 224 bytes on x86-64 (return address included), 224 bytes on ARM64, 224 bytes on RISC-V.
- Scratch: S(0), with n the validator count of head_state.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_validate_bls_to_execution_change_gossip` in the object of capella to gloas, with `_` before it on macOS; `lantern_validate_bls_to_execution_change_gossip` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- An argument after the sixth is on the stack on x86-64, as the core ABI says.
- Argument order: `seen`, `store`, `signed_bls_to_execution_change`, `current_time_ms`, `head_state`, `scratch`, `result`.

## Function `lantern_validate_blob_sidecar_gossip`

The spec's validate_blob_sidecar_gossip for one message of `blob_sidecar_{subnet_id}`.

### Signature

```
lantern_validate_blob_sidecar_gossip(seen, store, blob_sidecar, current_time_ms, subnet_id, head_state, proposer_state, settings, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `seen` | state | [`Seen`](#type-seen) |
| `store` | input | [`Store`](fork-choice.md#type-store) |
| `blob_sidecar` | input | `BlobSidecar` |
| `current_time_ms` | input | u64 |
| `subnet_id` | input | u64 |
| `head_state` | input | `BeaconState`: `store.block_states[get_head(store).root]` |
| `proposer_state` | input | `BeaconState`: a copy of `store.block_states` of the message's parent block after process_slots to the message's slot; read only when the parent is a node of the store and the message's slot is after the parent's |
| `settings` | input | asm-crypto `KzgSettings` |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID` when every check holds and seen holds the message, `LANTERN_GOSSIP_IGNORE` or `LANTERN_GOSSIP_REJECT` for the first failed check of the spec, or the code of a spec failure that raises another exception (then the spec gives no answer for gossip). Only `LANTERN_VALID` changes seen.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short, or a part of seen is full when every check held. Nothing is changed: the caller grows seen with lantern_seen_copy and calls again.

### Caller must

- Pass the head state and the proposer state of the spec's steps. The spec copies `store.block_states[block.parent_root]` and runs process_slots on it; the caller does that once for each parent and slot.

### Function does

- Makes the checks in spec order, but one: the time checks of its block header (not from a future slot, after the finalized slot: lantern_sidecar_time) come first, before the seen check, and again in lantern_header_checks. So an old sidecar with a representable finalized slot gets [IGNORE] whatever seen holds (lantern_seen_prune); an old one that fails a [REJECT] check the spec makes first gets [IGNORE] where the spec gives [REJECT].
- Writes to seen only after the last check: "If the result is `valid`, update the store as the validation function would".
- compute_time_at_slot_ms gives UINT64_MAX when the time does not fit in a u64, so such a slot is in the future; is_future_epoch is true when current_time_ms + `MAXIMUM_GOSSIP_CLOCK_DISPARITY` is before the genesis time, where the spec's subtraction raises.
- `prior_header != header` compares the two headers: their hash_tree_root, then, when those are equal, their decoded bytes, so that a hash collision cannot pass.
- `blob_sidecar_{subnet_id}`: the index limit is `MAX_BLOBS_PER_BLOCK` (deneb) or `MAX_BLOBS_PER_BLOCK_ELECTRA` (electra). A blob, commitment or proof that `crypto_kzg_verify_blob_kzg_proof` cannot decode gives `LANTERN_GOSSIP_REJECT`, where the spec's verify_blob_kzg_proof raises.
- Verifies a KZG proof with `crypto_kzg_verify_blob_kzg_proof` of asm-crypto.
- Reads the config values of the store's copy.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 192 bytes on x86-64 (return address included), 176 bytes on ARM64, 176 bytes on RISC-V.
- Scratch: S(2), with n the validator count of proposer_state, and at least `CRYPTO_KZG_SCRATCH` of asm-crypto, with n the validator count of head_state.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_validate_blob_sidecar_gossip` in the object of deneb to electra, with `_` before it on macOS; `lantern_validate_blob_sidecar_gossip` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- An argument after the eighth (the sixth on x86-64) is on the stack, as the core ABI says.
- Argument order: `seen`, `store`, `blob_sidecar`, `current_time_ms`, `subnet_id`, `head_state`, `proposer_state`, `settings`, `scratch`, `result`.

## Function `lantern_validate_data_column_sidecar_gossip`

The spec's validate_data_column_sidecar_gossip for one message of `data_column_sidecar_{subnet_id}`.

### Signature

```
lantern_validate_data_column_sidecar_gossip(seen, store, sidecar, current_time_ms, subnet_id, head_state, proposer_state, settings, scratch, result) -> status   (fulu)
lantern_validate_data_column_sidecar_gossip(seen, store, sidecar, current_time_ms, subnet_id, block_state, settings, scratch, result) -> status                 (gloas)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `seen` | state | [`Seen`](#type-seen) |
| `store` | input | [`Store`](fork-choice.md#type-store) |
| `sidecar` | input | `DataColumnSidecar`, or `PartialDataColumnSidecar` for the partial check |
| `current_time_ms` | input | u64 |
| `subnet_id` | input | u64 |
| `head_state` | input | `BeaconState`: `store.block_states[get_head(store).root]`; fulu only |
| `proposer_state` | input | `BeaconState`: a copy of `store.block_states` of the message's parent block after process_slots to the message's slot; read only when the parent is a node of the store and the message's slot is after the parent's; fulu only |
| `block_state` | input | `BeaconState`: `store.block_states[sidecar.beacon_block_root]`, read only when the root is a node of the store; gloas only |
| `settings` | input | asm-crypto `KzgSettings` |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID` when every check holds and seen holds the message, `LANTERN_GOSSIP_IGNORE` or `LANTERN_GOSSIP_REJECT` for the first failed check of the spec, or the code of a spec failure that raises another exception (then the spec gives no answer for gossip). Only `LANTERN_VALID` changes seen.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short, or a part of seen is full when every check held. Nothing is changed: the caller grows seen with lantern_seen_copy and calls again.

### Caller must

- Pass the head state and the proposer state of the spec's steps (fulu), or the post-state of the sidecar's block (gloas). The spec copies `store.block_states[block.parent_root]` and runs process_slots on it; the caller does that once for each parent and slot.

### Function does

- Makes the checks in spec order, but one: the time checks of its block header (not from a future slot, after the finalized slot: lantern_sidecar_time) come first, before the seen check, and again in lantern_header_checks. So an old sidecar with a representable finalized slot gets [IGNORE] whatever seen holds (lantern_seen_prune); an old one that fails a [REJECT] check the spec makes first gets [IGNORE] where the spec gives [REJECT].
- Writes to seen only after the last check: "If the result is `valid`, update the store as the validation function would".
- compute_time_at_slot_ms gives UINT64_MAX when the time does not fit in a u64, so such a slot is in the future; is_future_epoch is true when current_time_ms + `MAXIMUM_GOSSIP_CLOCK_DISPARITY` is before the genesis time, where the spec's subtraction raises.
- Gloas: the checks of the sidecar's block (it has been seen, it passed validation) come first, before the seen check, so a sidecar whose key lantern_seen_prune dropped gets [IGNORE]. The bid of the spec's steps is `block_state.latest_execution_payload_bid`: the post-state of a block holds the bid of its body.
- Fulu: `prior_header != header` compares the two headers: their hash_tree_root, then, when those are equal, their decoded bytes, so that a hash collision cannot pass.
- Reads the config values of the store's copy.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own, fulu: 192 bytes on x86-64 (return address included), 176 bytes on ARM64, 176 bytes on RISC-V.
- Stack of its own, gloas: 384 bytes on x86-64 (return address included), 400 bytes on ARM64, 384 bytes on RISC-V.
- Scratch, fulu: S(0), and what the inclusion proof and the KZG check of the sidecar need, with n the validator count of head_state.
- Scratch, gloas: what the KZG check of the sidecar needs.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_validate_data_column_sidecar_gossip` in the object of fulu and gloas, with `_` before it on macOS; `lantern_validate_data_column_sidecar_gossip` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- An argument after the eighth (the sixth on x86-64) is on the stack, as the core ABI says.
- Argument order: `seen`, `store`, `sidecar`, `current_time_ms`, `subnet_id`, `head_state`, `proposer_state`, `settings`, `scratch`, `result` in fulu; gloas has `block_state` in place of `head_state` and `proposer_state`.

## Function `lantern_validate_partial_data_column_sidecar_gossip`

The spec's validate_partial_data_column_sidecar_gossip for one message of partial columns.

### Signature

```
lantern_validate_partial_data_column_sidecar_gossip(seen, store, sidecar, current_time_ms, group_id, column_index, head_state, proposer_state, settings, scratch, result) -> status   (fulu)
lantern_validate_partial_data_column_sidecar_gossip(seen, store, sidecar, group_id, column_index, block_state, settings, scratch, result) -> status                                (gloas)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `seen` | state | [`Seen`](#type-seen) |
| `store` | input | [`Store`](fork-choice.md#type-store) |
| `sidecar` | input | `DataColumnSidecar`, or `PartialDataColumnSidecar` for the partial check |
| `current_time_ms` | input | u64; fulu only |
| `group_id` | input | `PartialDataColumnGroupID` |
| `column_index` | input | u64 |
| `head_state` | input | `BeaconState`: `store.block_states[get_head(store).root]`; fulu only |
| `proposer_state` | input | `BeaconState`: a copy of `store.block_states` of the message's parent block after process_slots to the message's slot; read only when the parent is a node of the store and the message's slot is after the parent's; fulu only |
| `block_state` | input | `BeaconState`: `store.block_states[group_id.beacon_block_root]`, read only when the root is a node of the store; gloas only |
| `settings` | input | asm-crypto `KzgSettings` |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID` when every check holds and seen holds the message, `LANTERN_GOSSIP_IGNORE` or `LANTERN_GOSSIP_REJECT` for the first failed check of the spec, or the code of a spec failure that raises another exception (then the spec gives no answer for gossip). Only `LANTERN_VALID` changes seen, except that it keeps a header it recorded before a failed cell check, as the spec does.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short, or a part of seen is full when every check held. Nothing is changed: the caller grows seen with lantern_seen_copy and calls again.

### Caller must

- Pass the head state and the proposer state of the spec's steps (fulu), or the post-state of the group's block (gloas). The spec copies `store.block_states[block.parent_root]` and runs process_slots on it; the caller does that once for each parent and slot.

### Function does

- Makes the checks in spec order, and writes to seen only after the last one: "If the result is `valid`, update the store as the validation function would".
- compute_time_at_slot_ms gives UINT64_MAX when the time does not fit in a u64, so such a slot is in the future; is_future_epoch is true when current_time_ms + `MAXIMUM_GOSSIP_CLOCK_DISPARITY` is before the genesis time, where the spec's subtraction raises.
- Gloas: the sidecar carries no header, and the spec's gloas function keeps nothing in seen; seen gives the blocks of `store.blocks` that have no post-state. The bid of the spec's steps is `block_state.latest_execution_payload_bid`.
- Fulu: `prior_header != header` compares the two headers: their hash_tree_root, then, when those are equal, their decoded bytes, so that a hash collision cannot pass.
- With cells, checks that scratch holds what the KZG check needs before it records a new header, so a short scratch changes no byte of seen.
- Reads the config values of the store's copy.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own, fulu: 272 bytes on x86-64 (return address included), 256 bytes on ARM64, 256 bytes on RISC-V.
- Stack of its own, gloas: 208 bytes on x86-64 (return address included), 208 bytes on ARM64, 208 bytes on RISC-V.
- Scratch, fulu: S(0), and what the inclusion proof and the KZG check of the sidecar need, with n the validator count of head_state.
- Scratch, gloas: what the KZG check of the sidecar needs.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_validate_partial_data_column_sidecar_gossip` in the object of fulu and gloas, with `_` before it on macOS; `lantern_validate_partial_data_column_sidecar_gossip` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- An argument after the eighth (the sixth on x86-64) is on the stack, as the core ABI says.
- Argument order: `seen`, `store`, `sidecar`, `current_time_ms`, `group_id`, `column_index`, `head_state`, `proposer_state`, `settings`, `scratch`, `result` in fulu; `seen`, `store`, `sidecar`, `group_id`, `column_index`, `block_state`, `settings`, `scratch`, `result` in gloas.

## Function `lantern_validate_execution_payload_envelope_gossip`

The spec's validate_execution_payload_envelope_gossip for one message of `execution_payload`.

### Signature

```
lantern_validate_execution_payload_envelope_gossip(seen, store, signed_execution_payload_envelope, block_state, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `seen` | state | [`Seen`](#type-seen) |
| `store` | input | [`Store`](fork-choice.md#type-store) |
| `signed_execution_payload_envelope` | input | `SignedExecutionPayloadEnvelope` |
| `block_state` | input | `BeaconState`: `store.block_states[envelope.beacon_block_root]`; read only when the root is a node of the store |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID` when every check holds and seen holds the message, `LANTERN_GOSSIP_IGNORE` or `LANTERN_GOSSIP_REJECT` for the first failed check of the spec, or the code of a spec failure that raises another exception (then the spec gives no answer for gossip). Only `LANTERN_VALID` changes seen.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short, or the `roots` part of seen has room for fewer than two entries when every check held. Nothing is changed: the caller grows seen with lantern_seen_copy and calls again.

### Caller must

- Pass the block state of the spec's steps.

### Function does

- Makes the checks in spec order, and writes to seen only after the last one: "If the result is `valid`, update the store as the validation function would".
- The spec's `block.body.signed_execution_payload_bid.message` is `block_state.latest_execution_payload_bid`: process_execution_payload_bid of the block writes its bid there, and no later step of the block changes it.
- get_max_payload_gas_limit: lantern_get_max_payload_gas_limit. A full ancestor whose payload is not verified, where the spec's `store.payloads` read raises, gives `result` `LANTERN_INVALID_PARENT_PAYLOAD`.
- compute_execution_block_hash: lantern_compute_execution_block_hash.
- Adds a `SEEN_ROOT_ENVELOPE` entry for (block root, builder index) and a `SEEN_ROOT_PAYLOAD` entry for the payload's `block_hash` with its `gas_limit`: the spec's `seen.execution_payloads` keeps the whole payload, and `gas_limit` is the one field a check reads.
- Reads the config values of the store's copy.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 464 bytes on x86-64 (return address included), 464 bytes on ARM64, 464 bytes on RISC-V.
- Scratch: the larger of `LANTERN_SCRATCH_FIXED` + 24 + `Withdrawal__mem` × the count of the longer of `payload.withdrawals` and `block_state.payload_expected_withdrawals`, and what lantern_compute_execution_block_hash needs for the payload.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_validate_execution_payload_envelope_gossip` in the object of gloas, with `_` before it on macOS; `lantern_validate_execution_payload_envelope_gossip` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `seen`, `store`, `signed_execution_payload_envelope`, `block_state`, `scratch`, `result`.

## Function `lantern_validate_payload_attestation_message_gossip`

The spec's validate_payload_attestation_message_gossip for one message of `payload_attestation_message`.

### Signature

```
lantern_validate_payload_attestation_message_gossip(seen, store, payload_attestation_message, current_time_ms, head_state, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `seen` | state | [`Seen`](#type-seen) |
| `store` | input | [`Store`](fork-choice.md#type-store) |
| `payload_attestation_message` | input | `PayloadAttestationMessage` |
| `current_time_ms` | input | u64 |
| `head_state` | input | `BeaconState`: `store.block_states[get_head(store).root]` |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID` when every check holds and seen holds the message, `LANTERN_GOSSIP_IGNORE` or `LANTERN_GOSSIP_REJECT` for the first failed check of the spec, or the code of a spec failure that raises another exception (then the spec gives no answer for gossip). Only `LANTERN_VALID` changes seen.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short, or a part of seen is full when every check held. Nothing is changed: the caller grows seen with lantern_seen_copy and calls again.

### Caller must

- Pass the head state of the spec's steps.

### Function does

- Makes the checks in spec order, and writes to seen only after the last one: "If the result is `valid`, update the store as the validation function would".
- The seen key is a `SEEN_PAYLOAD_ATTESTATION` key of (`data.slot`, validator index); lantern_seen_prune keeps it while is_current_slot can hold, so a message whose key was dropped gets [IGNORE] from is_current_slot, as from the spec's seen check.
- get_ptc: lantern_get_ptc of head_state.
- The signature check: lantern_verify_signed with `DOMAIN_PTC_ATTESTER` at the epoch of `data.slot`.
- Reads the config values of the store's copy.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 256 bytes on x86-64 (return address included), 256 bytes on ARM64, 256 bytes on RISC-V.
- Scratch: S(0), with n the validator count of head_state.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_validate_payload_attestation_message_gossip` in the object of gloas, with `_` before it on macOS; `lantern_validate_payload_attestation_message_gossip` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- An argument after the sixth is on the stack on x86-64, as the core ABI says.
- Argument order: `seen`, `store`, `payload_attestation_message`, `current_time_ms`, `head_state`, `scratch`, `result`.

## Function `lantern_validate_execution_payload_bid_gossip`

The spec's validate_execution_payload_bid_gossip for one message of `execution_payload_bid`.

### Signature

```
lantern_validate_execution_payload_bid_gossip(seen, store, signed_execution_payload_bid, current_time_ms, head, parent_state, bid_state, parent_envelope, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `seen` | state | [`Seen`](#type-seen) |
| `store` | input | [`Store`](fork-choice.md#type-store) |
| `signed_execution_payload_bid` | input | `SignedExecutionPayloadBid` |
| `current_time_ms` | input | u64 |
| `head` | input | [`ForkChoiceNode`](fork-choice.md#type-forkchoicenode): get_head(store) |
| `parent_state` | input | `BeaconState`: `store.block_states[bid.parent_block_root]`; read only when the root is a node of the store |
| `bid_state` | input | `BeaconState`: a copy of `parent_state` after process_slots to `bid.slot`; read only when the checks before the builder index check hold |
| `parent_envelope` | input | `SignedExecutionPayloadEnvelope` whose message is `store.payloads[bid.parent_block_root]`, or a null pointer when the store holds none |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID` when every check holds and seen holds the message, `LANTERN_GOSSIP_IGNORE` or `LANTERN_GOSSIP_REJECT` for the first failed check of the spec, or the code of a spec failure that raises another exception (then the spec gives no answer for gossip). Only `LANTERN_VALID` changes seen.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short, or the `roots` part of seen has room for fewer than two entries when every check held. Nothing is changed: the caller grows seen with lantern_seen_copy and calls again.

### Caller must

- Pass the head, the states and the envelope of the spec's steps. The spec copies `store.block_states[bid.parent_block_root]` and runs process_slots on it; the caller does that once for each parent and slot.

### Function does

- Makes the checks in spec order, and writes to seen only after the last one: "If the result is `valid`, update the store as the validation function would".
- A `bid.slot` of 0 gives `result` `LANTERN_INVALID_OVERFLOW`: the spec's `slot - 1` raises.
- get_shuffling_dependent_root: the ancestor of the parent's node at compute_shuffling_dependent_slot(proposal_epoch) (lantern_ancestor); a chain that ends above that slot, where the spec's `store.blocks` read raises, gives its status as `result`.
- `seen.proposer_preferences`, `seen.execution_payloads`, `seen.execution_payload_bid_counts` and `seen.best_execution_payload_bid` are the `SeenRoot` entries of their kinds (lantern_seen_find_root); a bid count key with no entry reads 0, as the spec's `Counter`.
- Resolves the [bid compatibility query](#function-lantern_is_bid_compatible_with_head) using the supplied head, the block and its bid. An overflowing head slot successor on either the reorg or full-head path gives `LANTERN_INVALID_OVERFLOW` as the result. Reuses the two local key buffers for committee lookups and reconstructs the keys from the immutable bid before updating Seen.
- The builder exit check reads the `builder_exits` of `parent_envelope`'s message. A null `parent_envelope` there, where the spec's `store.payloads` read raises, gives `result` `LANTERN_INVALID_PARENT_PAYLOAD`.
- Adds 1 to the bid count entry, or adds one with count 1, and sets the best bid entry to `bid.value`, or adds one.
- Reads the config values of the store's copy.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 496 bytes on x86-64 (return address included), 496 bytes on ARM64, 496 bytes on RISC-V.
- Scratch: `LANTERN_SCRATCH_FIXED` bytes.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_validate_execution_payload_bid_gossip` in the object of gloas, with `_` before it on macOS; `lantern_validate_execution_payload_bid_gossip` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- An argument after the eighth (the sixth on x86-64) is on the stack, as the core ABI says.
- Argument order: `seen`, `store`, `signed_execution_payload_bid`, `current_time_ms`, `head`, `parent_state`, `bid_state`, `parent_envelope`, `scratch`, `result`.

## Function `lantern_validate_proposer_preferences_gossip`

The spec's validate_proposer_preferences_gossip for one message of `proposer_preferences`.

### Signature

```
lantern_validate_proposer_preferences_gossip(seen, store, signed_proposer_preferences, current_time_ms, head, dependent_state, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `seen` | state | [`Seen`](#type-seen) |
| `store` | input | [`Store`](fork-choice.md#type-store) |
| `signed_proposer_preferences` | input | `SignedProposerPreferences` |
| `current_time_ms` | input | u64 |
| `head` | input | [`ForkChoiceNode`](fork-choice.md#type-forkchoicenode): get_head(store) |
| `dependent_state` | input | `BeaconState`: a copy of `store.block_states[preferences.dependent_root]`, after process_slots to compute_shuffling_lookahead_start_slot of the proposal epoch when its slot is below that slot; read only when the root is a node of the store |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID` when every check holds and seen holds the message, `LANTERN_GOSSIP_IGNORE` or `LANTERN_GOSSIP_REJECT` for the first failed check of the spec, or the code of a spec failure that raises another exception (then the spec gives no answer for gossip). Only `LANTERN_VALID` changes seen.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short, or the `roots` part of seen is full when every check held. Nothing is changed: the caller grows seen with lantern_seen_copy and calls again.

### Caller must

- Pass the head and the state of the spec's steps.

### Function does

- Makes the checks in spec order, and writes to seen only after the last one: "If the result is `valid`, update the store as the validation function would".
- is_valid_dependent_root: lantern_is_valid_dependent_root. Its scan of `store.blocks` reads the nodes of the store; a block that seen knows with no post-state is not a node, so it does not count.
- The signature domain: compute_domain of `DOMAIN_PROPOSER_PREFERENCES`, lantern_compute_fork_version of the proposal epoch and the `genesis_validators_root` of dependent_state.
- In fulu: the messages of the epoch before the gloas fork (gloas p2p-interface.md, proposer_preferences: nodes SHOULD subscribe to the topic at least one epoch before the fork, and proposers SHOULD broadcast their preferences in the epoch before it). The domain's fork version is the config's `GLOAS_FORK_VERSION`: compute_fork_version of gloas gives it for a proposal epoch at least `GLOAS_FORK_EPOCH`, which the check before it makes sure of.
- Adds a `SEEN_ROOT_PREFERENCES` entry for (proposal slot, dependent root) with the `target_gas_limit` and the `fee_recipient`: the spec's `seen.proposer_preferences` keeps the whole message, and those are the fields a check reads.
- Reads the config values of the store's copy.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 432 bytes on x86-64 (return address included), 432 bytes on ARM64, 432 bytes on RISC-V.
- Scratch: `LANTERN_SCRATCH_FIXED` bytes.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_validate_proposer_preferences_gossip` in the objects of fulu and gloas, with `_` before it on macOS; `lantern_validate_proposer_preferences_gossip` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- An argument after the sixth is on the stack on x86-64, as the core ABI says.
- Argument order: `seen`, `store`, `signed_proposer_preferences`, `current_time_ms`, `head`, `dependent_state`, `scratch`, `result`.

## Function `lantern_block_lookup`

Locates the block for a root. Store nodes take precedence over [SeenBlock](#type-seenblock) entries.

### Signature

```
lantern_block_lookup(newest, query, seen, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `newest` | input | Newest Store node root, or `seen` when the Store has no nodes |
| `query` | input | 64 bytes holding the root, total row count, negated Store stride modulo 2^64, Store row count and Seen stride |
| `seen` | input | Root at the start of the first SeenBlock, unused when that range is empty |
| `out` | output | One u64 rank |

### Returns

- `OK` for every valid call, including an unknown root.

### Caller must

- Supply stable public views and an independent writable output. Use 8-byte aligned pointers. Establish the readable extent of the query and the 32 root bytes at every row from the owning tables.
- Supply the actual row counts with a representable sum. Each occupied range has an 8-byte aligned stride of at least 32 bytes. The backwards walk cannot cross address zero.
- Prepare the views, call and use the result only when the root, ranges and search order may be disclosed.

### Function does

- Searches the Store from newest to oldest, followed by Seen from first to last. It compares all 32 root bytes and writes the zero-based rank of the first match. It writes 2^64 − 1 when neither range contains the root.
- For rank `r` below the Store count `n`, the caller reads node `n − 1 − r` and reports source 2. Otherwise a hit selects Seen row `r − n`, node `NODE_NONE` and source 1. The selected row supplies the payload status and slot.
- The caller decodes a miss as `NODE_NONE`, source 0, `PAYLOAD_STATUS_NOT_VALIDATED` and slot 0.

### Function never

- Reads payloads or slots, writes outside the output word or retains a pointer.
- Calls another function or the OS.

### Limits

- Reads at most the total row count in keys. Uses 8 bytes of stack on x86-64 for the return address and none on ARM64 or RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_block_lookup`, local to each fork object.
- Uses the section 6 core ABI in signature order. The caller reserves 88 bytes for the query, output and two local table addresses.

### Reference

- [BlockLookup.ref and agreement](../../lean/Reference/LanternReference/BlockLookup.lean) use ETHLIB roots and prove that the decoded rank selects the same row as [FindNode](../../lean/Reference/LanternReference/FindNode.lean) followed on a miss by [RootLookup](../../lean/Reference/LanternReference/RootLookup.lean).
- [Vectors](../../tests/generator/block_lookup.py) cover the empty ranges, duplicate hits, both preset strides, every split through six rows and all 256 single-bit differences. The [binding check](../../tests/runner/check_block_lookup_linked.py) checks the caller setup and metadata reads in each fork.

### Proofs

- `equal` proves the lookup, memory access bounds, return convention and step bound.
- `publicTrace` and `controlTrace` prove the public observations and instruction path agree for equal public inputs.
- `nonVacuity` exhibits an admissible call.
- The expected statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_block_lookup/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_block_lookup/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_block_lookup/Statement.lean).

## Function `lantern_checkpoint_is`

Checks whether the checkpoint block of a node matches the attestation target.

### Signature

```
lantern_checkpoint_is(store, node, checkpoint, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | [`Store`](fork-choice.md#type-store) |
| `node` | input | u64 live block index |
| `checkpoint` | input | u64 epoch followed by a 32-byte root |
| `out` | output | u64 flag |

### Returns

- Returns `LANTERN_OK` with 1 for a match and 0 for a mismatch.
- Returns `LANTERN_INVALID_OVERFLOW` if the epoch start exceeds u64, or `LANTERN_INVALID_UNKNOWN_BLOCK` if the walk needs a missing parent.

### Caller must

- Supply aligned, accessible, stable public inputs and a separate writable, aligned 8-byte output. All four pointers have 8-byte alignment.
- Establish the store extent independently. Its header gives that extent, block offset 2224 and the live count. All live rows fit, with stride 576 on mainnet and 328 on minimal.
- Pass an index below the live count. Every parent is missing (all bits set) or has a smaller index. For the ETHLIB view, each row represents its block and the parent links, slots and payload statuses agree with the store.

### Function does

- Computes the epoch start for the preset and follows parents to the first slot at or before it, starting with the supplied block.
- Compares the whole root and writes the flag only on success.

### Function never

- Changes an input, writes outside `out`, or changes `out` on failure.
- Calls another function, retains a pointer or makes an OS call.

### Effects

- None.

### Limits

- At most one visit per live block. No scratch buffer. Stack use including the return address is 8 bytes on x86-64 and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_checkpoint_is`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Pass pointers to `store`, `node`, `checkpoint` and `out` in that order. Return the status in the integer return register.

### Reference

- ETHLIB `EthLib.Consensus.Store.getCheckpointBlock` and equality of the resulting root with the attestation target's root.
- [CheckpointIs.agrees](../../lean/Reference/LanternReference/CheckpointIs.lean) relates the checked walk to ETHLIB. The [vectors](../../tests/generator/checkpoint_is.py) cover both presets, missing parents, slot gaps, overflow and a mismatch in each root byte.
- The [linked-code check](../../tests/runner/check_checkpoint_is_linked.py) checks the leaf, the two gossip call sites and their status-gated flag loads. The enclosing validations remain separate proof obligations.

### Proofs

- `equal` proves the checkpoint comparison, error rollback, memory access bounds, return convention and step bound.
- `publicTrace` and `controlTrace` prove the public observations and instruction path agree for equal public inputs.
- `nonVacuity` exhibits an admissible call.
- The expected statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_checkpoint_is/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_checkpoint_is/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_checkpoint_is/Statement.lean).

## Function `lantern_commitments_in_body`

is_valid_merkle_branch of a list of KZG commitments against a body root.

### Signature

```
lantern_commitments_in_body(scratch, commitments, count, branch, root) -> (status, valid)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `commitments` | input | `count` KZG commitments of 48 bytes |
| `count` | input | u64 in a register |
| `branch` | input | `KZG_COMMITMENTS_INCLUSION_PROOF_DEPTH` nodes of 32 bytes |
| `root` | input | Bytes32: the body root |

### Returns

- `LANTERN_OK`: the second value is 1 when the branch holds, else 0.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.

### Function does

- Hashes the list from a standalone copy at the end of `scratch`, then checks the branch at depth `KZG_COMMITMENTS_INCLUSION_PROOF_DEPTH` and index `BLOB_KZG_COMMITMENTS_SUBTREE_INDEX`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 192 bytes on x86-64 (return address included), 192 bytes on ARM64, 192 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_commitments_in_body`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns two values: x0, rax or a0, then x1, rdx or a1.
- Argument order: `scratch`, `commitments`, `count`, `branch`, `root`.

## Function `lantern_finalized_is_ancestor`

Checks whether the checkpoint block of a node matches the finalized checkpoint of the store.

### Signature

```
lantern_finalized_is_ancestor(store, node, checkpoint, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | [`Store`](fork-choice.md#type-store) |
| `node` | input | u64 live block index |
| `checkpoint` | input | u64 epoch followed by a 32-byte root |
| `out` | output | u64 flag |

### Returns

- Returns `LANTERN_OK` with 1 for a match and 0 for a mismatch.
- Returns `LANTERN_INVALID_OVERFLOW` if the epoch start exceeds u64, or `LANTERN_INVALID_UNKNOWN_BLOCK` if the walk needs a missing parent.

### Caller must

- Supply aligned, accessible, stable public inputs and a separate writable, aligned 8-byte output. All four pointers have 8-byte alignment.
- Establish the store extent independently. Its header gives that extent, block offset 2224 and the live count. All live rows fit, with stride 576 on mainnet and 328 on minimal.
- Pass an index below the live count. Every parent is missing (all bits set) or has a smaller index. For the ETHLIB view, each row represents its block and the parent links, slots and payload statuses agree with the store.
- Pass `store + 64` as `checkpoint`, the address of the finalized checkpoint.

### Function does

- Computes the epoch start for the preset and follows parents to the first slot at or before it, starting with the supplied block.
- Compares the whole root and writes the flag only on success.

### Function never

- Changes an input, writes outside `out`, or changes `out` on failure.
- Calls another function, retains a pointer or makes an OS call.

### Effects

- None.

### Limits

- At most one visit per live block. No scratch buffer. Stack use including the return address is 8 bytes on x86-64 and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_finalized_is_ancestor`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Pass pointers to `store`, `node`, `checkpoint` and `out` in that order. Return the status in the integer return register.

### Reference

- ETHLIB `EthLib.Consensus.Store.getCheckpointBlock` and equality of the resulting root with the root of the store's finalized checkpoint.
- [FinalizedIsAncestor.agrees](../../lean/Reference/LanternReference/FinalizedIsAncestor.lean) specializes the checked checkpoint walk to the finalized checkpoint of ETHLIB's store.
- The [shared vectors](../../tests/generator/checkpoint_is.py) supply the checkpoint in the store. The [linked-code check](../../tests/runner/check_finalized_is_ancestor_linked.py) checks each caller's arguments, status test and flag load. The enclosing validations remain separate proof obligations.

### Proofs

- `equal` proves the finalized checkpoint comparison, error rollback, memory access bounds, return convention and step bound.
- `publicTrace` and `controlTrace` prove the public observations and instruction path agree for equal public inputs.
- `nonVacuity` exhibits an admissible call.
- The expected statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_finalized_is_ancestor/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_finalized_is_ancestor/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_finalized_is_ancestor/Statement.lean).

## Function `lantern_finalized_slot`

The first slot of the store's finalized epoch, using the configured preset.

### Signature

```
lantern_finalized_slot(epoch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `epoch` | input | Pointer to the little-endian u64 `Store.finalized_checkpoint.epoch` |
| `out` | output | Pointer to a writable little-endian u64 slot |

### Returns

- `LANTERN_OK` (0) after writing the complete slot word.

### Caller must

- Supply an eight-byte-aligned, readable epoch word and an eight-byte-aligned, writable output word. Both extents must fit the address space.
- Keep the output disjoint from the input, code, constants and callee stack. Keep the input stable and retain exclusive write access to the output until return.
- When borrowing the epoch from a Store, establish the enclosing extent independently. The epoch starts at Store byte 64. The caller supplies a separate output on its stack.
- Provide the core ABI entry state and valid return path. The epoch, preset, addresses and result are public. The caller controls scheduling and disclosure of the result.

### Function does

- Replaces all eight output bytes with the checked product of the finalized
  epoch and `SLOTS_PER_EPOCH` (32 for mainnet, 8 for minimal).
- Writes `UINT64_MAX` if the product overflows. No successful product is
  `UINT64_MAX` with either preset.
### Function never

- Calls another function.
- Modifies bytes outside the output word.
- Makes an OS call.
- Keeps a pointer after it returns.

### Effects

- Earlier gossip outcomes take precedence. At a protocol finality check the caller maps the sentinel to `LANTERN_INVALID_OVERFLOW` in the result, preserving Seen. Early sidecar pruning defers this error to the ordered check.
- A representable finalized slot is an inclusive lower bound for the payload envelope. Blocks and sidecars must be strictly later.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.
- Retired instructions, including return: at most 9 on x86-64 and 8 on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_finalized_slot`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `epoch`, `out`.

### Reference

- The [Lean adapter](../../lean/Reference/LanternReference/FinalizedSlot.lean) maps the checked product from [ETHLIB computeStartSlotAtEpoch](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Time.lean#L85) to the slot word. The maximum unsigned word encodes exactly the overflow outcome for both presets.
- The [generator](../../tests/generator/finalized_slot.py) supplies independent boundary and guard cases for the [reference replay](../../tests/runner/finalized_slot.lean) and [guarded runner](../../tests/runner/finalized_slot.c). The [caller tests](../../tests/runner/finalized_slot_callers.c) check ordering and preservation in actual gossip operations.

### Proofs

- `equal` establishes the status, exact output and memory frame, permitted accesses, modeled ABI and execution bounds. The two-run claims compare data accesses and retired instruction addresses for the same public inputs. Expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_finalized_slot/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_finalized_slot/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_finalized_slot/Statement.lean).
- The [linked-code check](../../tests/runner/check_finalized_slot_linked.py) checks the leaf bytes, epoch address, output location, direct transfer and sentinel comparison. Full proofs of enclosing gossip operations remain separate.
- The x86-64 model omits the x87 control word and the ARM64 model omits FPCR. RISC-V requires the scalar Sail memory mapping. Runtime loading and executable permissions are caller and loader obligations. The traces describe architectural behavior.

## Function `lantern_sidecar_time`

Checks a sidecar header's slot before the caller consults Seen.

### Signature

```
lantern_sidecar_time(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | Seven little-endian u64 words |
| `out` | output | One writable little-endian u64 flag |

### Returns

- Returns `LANTERN_OK` after writing either 1 for early IGNORE or 0 to continue validation.

### Caller must

- Supply the header slot, slot duration in milliseconds, genesis time in milliseconds, current time in milliseconds, maximum gossip clock disparity in milliseconds, finalized epoch and `SLOTS_PER_EPOCH` in order. The last word must be 32 for mainnet or 8 for minimal.
- Establish the readable 56-byte view and writable eight-byte output independently. Align both to eight bytes and keep their extents within the address space. Separate the output from the input, code, constants and callee stack.
- Keep the input stable and retain exclusive write access to the output through return. Provide a valid core ABI entry and return path. The arguments, preset, clock, slot and result are public.
- Continue to the ordered header checks when validation requires them. These checks handle finalized-slot overflow.

### Function does

- Compares the latest acceptable time (current time plus disparity) with the slot start (slot times duration plus genesis time). Both times saturate at `UINT64_MAX`.
- Writes 1 if the slot start is later, or if the finalized epoch times `SLOTS_PER_EPOCH` fits in a u64 and is at least the header slot. Otherwise writes 0. Overflow in the finalized slot alone therefore leaves the decision to the ordered header checks.

### Function never

- Writes outside the output word or retains either pointer.
- Calls another function or the OS.

### Limits

- Uses eight stack bytes on x86-64 including the return address and none on ARM64 or RISC-V.

### ABI

- Role: L0. The symbol is local to the fork object and uses the section 6 core ABI in signature order.

### Reference

- [SidecarTime.futureAgreement and finalRule](../../lean/Reference/LanternReference/SidecarTime.lean) connect the clock comparison to ETHLIB's checked future-slot operation on its defined inputs and the finalized comparison to the checked epoch calculation. Outside the checked clock domain both time expressions use Lantern's saturating arithmetic.
- The [vectors](../../tests/generator/sidecar_time.py) cover both presets, equality, clock saturation and finalized-slot overflow. The [linked-code check](../../tests/runner/check_sidecar_time_linked.py) checks the leaf and the call sites in blob and data column gossip validation. It leaves the full enclosing operations for their own proofs.

### Proofs

- `equal` proves the early IGNORE decision, memory access bounds, return convention and step bound.
- `publicTrace` and `controlTrace` prove the public observations and instruction path agree for equal public inputs.
- `nonVacuity` exhibits an admissible call.
- The expected statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_sidecar_time/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_sidecar_time/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_sidecar_time/Statement.lean).

## Function `lantern_header_checks`

The checks of a block header that the sidecar topics share.

### Signature

```
lantern_header_checks(header) -> (status, result, parent)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `header` | input | `SignedBeaconBlockHeader` |

### Returns

- `LANTERN_OK`: the second value is `LANTERN_VALID`, `LANTERN_GOSSIP_IGNORE` or `LANTERN_GOSSIP_REJECT`, the third the parent node. For finalized epoch multiplication overflow it returns `LANTERN_INVALID_OVERFLOW` as the second value and a null third value.
- `LANTERN_BUFFER_TOO_SMALL`: the scratch is short.

### Function does

- Makes the checks of the sidecar topics from `lantern_is_future_slot` to the
  finalized ancestor, in spec order. On reaching the finalized-slot check it
  propagates an overflow before comparing against the wire slot.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 128 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_header_checks`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: seen in x19, rbx, s1; the store in x20, rbp, s2; current_time_ms in x22, r13, s4; the head state in x23, r14, s5; the scratch in x25, r15, s7. It changes none of them.
- It returns three values: x0, x1, x2 on ARM64; rax, rdx, rcx on x86-64; a0, a1, a2 on RISC-V.
- Argument order: `header`.

## Function `lantern_is_current_or_previous_epoch`

is_current_or_previous_epoch of the p2p spec.

### Signature

```
lantern_is_current_or_previous_epoch(store, epoch, current_time_ms) -> flag
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | [`Store`](fork-choice.md#type-store) |
| `epoch` | input | u64 in a register |
| `current_time_ms` | input | u64 in a register |

### Caller must

- `store` points to an 8-byte aligned, non-wrapping `Store` (`2224` bytes) with `store.config.SLOT_DURATION_MS > 0`.
- `epoch` and `current_time_ms` fit in unsigned 64-bit integers (`< 2^64`).
- `current_time_ms + store.config.MAXIMUM_GOSSIP_CLOCK_DISPARITY < 2^64 - 1`.

### Function does

- Returns 1 when the current time is within epoch `epoch` or epoch `epoch` + 1, with the `MAXIMUM_GOSSIP_CLOCK_DISPARITY` allowance, as the spec's two is_within_epoch calls give, else 0.
- Reads the config values of the store's copy.

### Function never

- Writes memory but its own stack.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_is_current_or_previous_epoch`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `store`, `epoch`, `current_time_ms`.

## Function `lantern_is_future_epoch`

is_future_epoch of the p2p spec.

### Signature

```
lantern_is_future_epoch(store, epoch, current_time_ms) -> flag
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | [`Store`](fork-choice.md#type-store) |
| `epoch` | input | u64 in a register |
| `current_time_ms` | input | u64 in a register |

### Caller must

- `store` is an 8-byte aligned, non-wrapping `Store` (`2224` bytes) with `store.config.SLOT_DURATION_MS > 0`.
- `epoch` and `current_time_ms` fit in unsigned 64-bit integers (`< 2^64`).
- `current_time_ms + store.config.MAXIMUM_GOSSIP_CLOCK_DISPARITY < 2^64`.

### Function does

- Returns 1 when the epoch of the slot at `current_time_ms` + `MAXIMUM_GOSSIP_CLOCK_DISPARITY` is below `epoch`, else 0.
- Returns 1 when current_time_ms + `MAXIMUM_GOSSIP_CLOCK_DISPARITY` is before the genesis time, where the spec's subtraction raises.
- Reads the config values of the store's copy.

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_is_future_epoch`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Registers it changes, on ARM64 and x86-64: x0, x3, x4, x16; rax, rcx, rdx.
- Argument order: `store`, `epoch`, `current_time_ms`.

### Reference

- `lean/Reference/LanternReference/IsFutureEpoch.lean`: `Lantern.Reference.IsFutureEpoch.spec` backed by `EthLib.Consensus.Gossip.Seen` (`EthLib.Consensus.Store.isFutureEpoch`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_is_future_epoch.Equal`): `Lantern.X86_64.lantern_is_future_epoch.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 12`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_is_future_epoch.Equal`): `Lantern.ARM64.lantern_is_future_epoch.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 12`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_is_future_epoch.Equal`): `Lantern.RISCV64.lantern_is_future_epoch.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 11`, `stackBound = 0`).

## Function `lantern_is_future_slot`

is_future_slot of the p2p spec.

### Signature

```
lantern_is_future_slot(store, slot, current_time_ms) -> flag
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | [`Store`](fork-choice.md#type-store) |
| `slot` | input | u64 in a register |
| `current_time_ms` | input | u64 in a register |

### Caller must

- Pass a valid, readable, 8-byte aligned, non-wrapping `Store` buffer `store` of at least `STORE_FIXED` (`2224`) bytes (`store % 8 == 0`, `Fits store 2224`).
- Pass `slot` and `current_time_ms` as 64-bit unsigned integers (`slot < 2^64`, `current_time_ms < 2^64`).
- Ensure `store.config.SLOT_DURATION_MS` (64-bit unsigned integer at `store + 416`) is nonzero.
- Ensure `current_time_ms + store.config.MAXIMUM_GOSSIP_CLOCK_DISPARITY < 2^64 - 1` (`MAXIMUM_GOSSIP_CLOCK_DISPARITY` at `store + 640`).

### Function does

- Returns 1 when `current_time_ms` + `MAXIMUM_GOSSIP_CLOCK_DISPARITY` is before the start of `slot`, else 0.
- A slot whose start time does not fit in a u64 is in the future.
- Reads the config values of the store's copy.

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_is_future_slot`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Registers it changes, on ARM64 and x86-64: x0, x3, x4, x16, x17; rax, rcx, r8.
- Argument order: `store`, `slot`, `current_time_ms`.

### Reference

- `lean/Reference/LanternReference/IsFutureSlot.lean`: `Lantern.Reference.IsFutureSlot.spec` backed by `ImportedEthLib` (`EthLib.Consensus.Store.isFutureSlot`), with `Lantern.Reference.IsFutureSlot.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_is_future_slot.Equal`): `Lantern.X86_64.lantern_is_future_slot.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 15`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_is_future_slot.Equal`): `Lantern.ARM64.lantern_is_future_slot.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 14`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_is_future_slot.Equal`): `Lantern.RISCV64.lantern_is_future_slot.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 13`, `stackBound = 0`).

## Function `lantern_is_within_slot_range`

is_within_slot_range of the p2p spec.

### Signature

```
lantern_is_within_slot_range(store, slot, slot_range, current_time_ms) -> flag
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | [`Store`](fork-choice.md#type-store) |
| `slot` | input | u64 in a register |
| `slot_range` | input | u64 in a register |
| `current_time_ms` | input | u64 in a register |

### Caller must

- Pass a valid, readable, 8-byte aligned, non-wrapping `Store` buffer `store` of at least `STORE_FIXED` (`2224`) bytes (`store % 8 == 0`, `Fits store 2224`).
- Pass `slot`, `slot_range`, and `current_time_ms` as 64-bit unsigned integers (`slot < 2^64`, `slot_range < 2^64`, `current_time_ms < 2^64`).
- Ensure `store.config.SLOT_DURATION_MS` (u64 at `store + 416`) is nonzero.
- Ensure `current_time_ms + store.config.MAXIMUM_GOSSIP_CLOCK_DISPARITY < 2^64 - 1` (`MAXIMUM_GOSSIP_CLOCK_DISPARITY` u64 at `store + 640`).

### Function does

- Returns 1 when the current time is within the inclusive slot range [`slot`, `slot` + `slot_range`], with the `MAXIMUM_GOSSIP_CLOCK_DISPARITY` allowance on both ends, else 0.
- Reads the config values of the store's copy.

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_is_within_slot_range`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Registers it changes, on ARM64 and x86-64: x0, x4 to x6, x16, x17; rax, r8, r9.
- Argument order: `store`, `slot`, `slot_range`, `current_time_ms`.

### Reference

- `lean/Reference/LanternReference/IsWithinSlotRange.lean`: `Lantern.Reference.IsWithinSlotRange.spec` backed by `ImportedEthLib` (`EthLib.Consensus.Store.isWithinSlotRange`), with `Lantern.Reference.IsWithinSlotRange.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_is_within_slot_range.Equal`): `Lantern.X86_64.lantern_is_within_slot_range.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 33`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_is_within_slot_range.Equal`): `Lantern.ARM64.lantern_is_within_slot_range.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 32`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_is_within_slot_range.Equal`): `Lantern.RISCV64.lantern_is_within_slot_range.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 32`, `stackBound = 0`).

## Function `lantern_is_current_or_next_slot`

is_current_or_next_slot of the gloas p2p spec.

### Signature

```
lantern_is_current_or_next_slot(store, slot, current_time_ms) -> flag
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | [`Store`](fork-choice.md#type-store) |
| `slot` | input | u64 in a register, not 0 |
| `current_time_ms` | input | u64 in a register |

### Caller must

- Pass a slot that is not 0: the spec's `slot - 1` raises for slot 0.

### Function does

- Returns 1 when is_current_slot holds for `slot` or for `slot` - 1 (lantern_is_within_slot_range with range 0), else 0.
- Reads the config values of the store's copy.

### Function never

- Writes memory but its own stack.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 48 bytes on x86-64 (return address included), 48 bytes on ARM64, 48 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_is_current_or_next_slot`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `store`, `slot`, `current_time_ms`.

### Reference

- `lean/Reference/LanternReference/IsCurrentOrNextSlot.lean`: `Lantern.Reference.IsCurrentOrNextSlot.spec` backed by `ImportedEthLib` (`EthLib.Consensus.Gossip.Bid.Store.isCurrentOrNextSlot`), with `Lantern.Reference.IsCurrentOrNextSlot.capacity` (`CapacityRulesOutTooSmall`) and `callees := ["lantern_is_within_slot_range"]`.

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_is_current_or_next_slot.Equal`): `Lantern.X86_64.lantern_is_current_or_next_slot.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 83`, `stackBound = 56`, composed with `Lantern.X86_64.lantern_is_within_slot_range.equal`).
- **ARM64** (`LanternProofs.ARM64.lantern_is_current_or_next_slot.Equal`): `Lantern.ARM64.lantern_is_current_or_next_slot.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 79`, `stackBound = 48`, composed with `Lantern.ARM64.lantern_is_within_slot_range.equal`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_is_current_or_next_slot.Equal`): `Lantern.RISCV64.lantern_is_current_or_next_slot.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 96`, `stackBound = 48`, composed with `Lantern.RISCV64.lantern_is_within_slot_range.equal`).

## Function `lantern_is_past_slot`

is_past_slot of the gloas p2p spec.

### Signature

```
lantern_is_past_slot(store, slot, current_time_ms) -> flag
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | [`Store`](fork-choice.md#type-store) |
| `slot` | input | u64 in a register |
| `current_time_ms` | input | u64 in a register |

### Function does

- Returns 1 when `current_time_ms` is after the start of `slot` + `MAXIMUM_GOSSIP_CLOCK_DISPARITY`, else 0.
- A slot whose start time + `MAXIMUM_GOSSIP_CLOCK_DISPARITY` does not fit in a u64 is not past.
- Reads the config values of the store's copy.

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### Caller must

- `store` points to an 8-byte aligned, non-wrapping 2224-byte `Store` buffer (`STORE_FIXED` = `STORE_CONFIG + CONFIG_SIZE`).
- `slot` and `current_time_ms` are 64-bit unsigned integers passed in ABI registers.

### ABI

- Role: L1.
- Symbol: `lantern_is_past_slot`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `store`, `slot`, `current_time_ms`.

### Reference

- `lean/Reference/LanternReference/IsPastSlot.lean`: `Lantern.Reference.IsPastSlot.spec` backed by `ImportedEthLib` (`EthLib.Consensus.Store.isPastSlot`), with `Lantern.Reference.IsPastSlot.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_is_past_slot.Equal`): `Lantern.X86_64.lantern_is_past_slot.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 16`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_is_past_slot.Equal`): `Lantern.ARM64.lantern_is_past_slot.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 14`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_is_past_slot.Equal`): `Lantern.RISCV64.lantern_is_past_slot.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 14`, `stackBound = 0`).

## Function `lantern_is_gas_limit_target_compatible`

is_gas_limit_target_compatible of the gloas p2p spec.

### Signature

```
lantern_is_gas_limit_target_compatible(parent_gas_limit, gas_limit, target_gas_limit) -> (status, flag)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `parent_gas_limit` | input | u64 in a register |
| `gas_limit` | input | u64 in a register |
| `target_gas_limit` | input | u64 in a register |

### Returns

- `LANTERN_OK`: the second value is 1 when `gas_limit` is the gas limit the EIP-1559 rule moves `parent_gas_limit` to for `target_gas_limit`, else 0.
- `LANTERN_INVALID_OVERFLOW`: `parent_gas_limit` + the largest step does not fit in a u64, where the spec's `Uint64` raises.

### Function does

- Computes the EIP-1559 max delta `max_step = saturating_sub(parent_gas_limit // 1024, 1)` (`GAS_LIMIT_ADJUSTMENT_FACTOR = 1024`).
- Checks `parent_gas_limit + max_step` for 64-bit unsigned overflow; if it overflows `u64`, returns `LANTERN_INVALID_OVERFLOW`.
- Clamps `target_gas_limit` to `[parent_gas_limit - max_step, parent_gas_limit + max_step]` and returns `(LANTERN_OK, 1)` if `gas_limit` equals the clamped value, else `(LANTERN_OK, 0)`.

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### Caller must

- Pass `parent_gas_limit`, `gas_limit`, and `target_gas_limit` as 64-bit unsigned integers in the first three integer ABI argument registers (`rdi`, `rsi`, `rdx` on x86-64; `x0`, `x1`, `x2` on ARM64; `a0`, `a1`, `a2` on RISC-V).
- Satisfy the core ISA ABI (`ARCHITECTURE.md` section 6) with an aligned return address and valid caller stack frame.

### ABI

- Role: L1.
- Symbol: `lantern_is_gas_limit_target_compatible`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns two values: x0, rax or a0, then x1, rdx or a1.
- Argument order: `parent_gas_limit`, `gas_limit`, `target_gas_limit`.

### Reference

- `lean/Reference/LanternReference/IsGasLimitTargetCompatible.lean`: `Lantern.Reference.IsGasLimitTargetCompatible.spec` backed by `ImportedEthLib` (`EthLib.Consensus.isGasLimitTargetCompatible`), with `Lantern.Reference.IsGasLimitTargetCompatible.capacity` (`CapacityRulesOutTooSmall`) and `Lantern.Reference.IsGasLimitTargetCompatible.okFlagMatches`.

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_is_gas_limit_target_compatible.Equal`): `Lantern.X86_64.lantern_is_gas_limit_target_compatible.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 19`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_is_gas_limit_target_compatible.Equal`): `Lantern.ARM64.lantern_is_gas_limit_target_compatible.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 15`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_is_gas_limit_target_compatible.Equal`): `Lantern.RISCV64.lantern_is_gas_limit_target_compatible.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 13`, `stackBound = 0`).

## Function `lantern_get_builder_bid_limit`

Computes the number of bids a Gloas builder may forward for a slot and parent.

### Signature

```
lantern_get_builder_bid_limit(state, builder_index, limit) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` of Gloas |
| `builder_index` | input | Little-endian u64 buffer |
| `limit` | output | Little-endian u64 buffer |

### Returns

- `LANTERN_OK`: stores the builder's available balance in whole ether, rounded down.
- `LANTERN_INVALID_OVERFLOW`: the pending balance exceeds the u64 range. The output remains byte-for-byte unchanged.

### Caller must

- Provide 8-byte-aligned pointers and valid non-wrapping accessible extents. Provide eight readable bytes for `builder_index` and eight writable bytes for `limit`.
- Provide a well-formed Gloas `BeaconState` for the linked preset. The complete fixed header and the ordered `builders` and `builder_pending_withdrawals` parts fit the stored logical size. The independently granted readable extent covers that size and any trailing capacity.
- Provide an index below `state.builders.count`. `lantern_validate_execution_payload_bid_gossip` rejects higher indices before invoking this helper.
- Keep the complete output extent disjoint from both complete input extents, instruction bytes, constants, and the call chain's stack. The two read-only input extents may overlap.
- Keep the borrowed input and output extents stable against conflicting access through return. Protect the validated builder index and state layout across the enclosing caller's check and use.

### Function does

- Snapshots the builder index in an aligned stack word and calls [`lantern_get_pending_balance_to_withdraw_for_builder`](block-processing.md#function-lantern_get_pending_balance_to_withdraw_for_builder) with a private aligned output word.
- Propagates a pending balance failure before reading that private result or writing `limit`.
- Calculates `max(builder.balance - pending_balance, 0) / 1000000000` using unsigned integer division and stores the complete limit on success.
- Preserves both complete input extents. Only the selected builder balance, the builders PartRef, the builder index, and the pinned callee's pending-balance words are public inputs to the trace and result.

### Function never

- Reads the existing contents of `limit`.
- Makes an OS call.
- Retains a borrowed pointer after return.

### Limits

- Peak call-chain stack, including return storage: 56 bytes on x86-64, 48 bytes on ARM64 and RISC-V.
- Work is bounded by the two pending lists for the linked preset plus a fixed amount of caller work. The pending payment vector has 64 entries on mainnet and 16 on minimal.

### ABI

- Role: L1.
- Symbol: `lantern_get_builder_bid_limit`, local to its Gloas object.
- Convention: core ABI for each ISA.
- Argument order: `state`, `builder_index`, `limit`. The unsigned status is the sole register result.

### Reference

- [EthLib `getBuilderBidLimit`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Gossip/Bid.lean#L107), pinned at `1db5572e8a2fe0b0404741f619511cb9f2a496ef`.
- [Byte adapter and complete ABI contract](../../lean/Reference/LanternReference/GetBuilderBidLimit.lean).

### Proofs

- For the associated Gloas preset, the `equal` theorem assumes the complete ABI entry contract, the ISA memory and register admission conditions, and the exact linked caller and pending-balance callee images. It proves bounded return with the pinned EthLib result, preservation of both input extents and the core ABI-preserved registers, and an unchanged output on overflow.
- Registered equal, public trace, and control trace statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_get_builder_bid_limit/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_get_builder_bid_limit/Statement.lean), and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_get_builder_bid_limit/Statement.lean).

## Function `lantern_get_max_payload_gas_limit`

get_max_payload_gas_limit of the gloas p2p spec.

### Signature

```
lantern_get_max_payload_gas_limit(store, node) -> (status, limit)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | [`Store`](fork-choice.md#type-store) |
| `node` | input | u64 in a register: the index of the block's node |

### Returns

- `LANTERN_OK`: the second value is the gas limit of the payload of the closest full ancestor, P, + saturating_sub(P // 1024, 1); or the `gas_limit` of the node's bid when no ancestor in the store is full.
- `LANTERN_INVALID_PARENT_PAYLOAD`: the closest full ancestor's payload is not verified, where the spec's `store.payloads` read raises.
- `LANTERN_INVALID_OVERFLOW`: the limit does not fit in a u64.

### Caller must

- Call on `gloas` (`EthLib.Base.Fork.glamsterdam <= fk`).
- Pass an 8-byte aligned, non-wrapping `store` pointer (`Fits a.store STORE_FIXED`, `STORE_FIXED = 2224`) with an 8-byte aligned `blocks` array offset (`blocksPartOffset >= STORE_FIXED`) and `Fits (blocksBase m a) (blocksCount m a * blockNodeSize a.preset)` readable memory, and a valid node index `node < blocksCount m a` whose parent chain strictly decreases (`nodeParent < i` whenever `nodeParent != NODE_NONE`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with stack alignment per ABI and non-overlapping code, stack, and readable regions.

### Function does

- Reads `store.blocks` offset (`store + 264`) and starting `node.gas_limit` (`BLOCK_NODE_GAS_LIMIT = 280`), matching `EthLib.Consensus.Store.getMaxPayloadGasLimit`.
- Walks the `BlockNode` parent chain (`BLOCK_NODE_PARENT = 80`) from `node` while `parent != NODE_NONE` (`2^64 - 1`):
  - If `node.parent_payload == PAYLOAD_STATUS_FULL` (`1`, `BLOCK_NODE_PARENT_PAYLOAD = 256`), checks the parent node's `payload_verified` (`BLOCK_NODE_PAYLOAD_VERIFIED = 272`). If zero, returns `LANTERN_INVALID_PARENT_PAYLOAD` (`43`); otherwise reads parent's `gas_limit` (`P`), computes `P + saturating_sub(P // 1024, 1)`, and returns `LANTERN_INVALID_OVERFLOW` (`4`) on 64-bit unsigned overflow or `LANTERN_OK` (`0`) with the limit in the second return register (`rdx`, `x1`, `a1`).
  - Otherwise steps `cur := parent` and repeats.
- When reaching `parent == NODE_NONE` with no full ancestor, returns `LANTERN_OK` (`0`) with `node.gas_limit` in the second return register.

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_get_max_payload_gas_limit`, local to its object (`gloas`, presets `mainnet` and `minimal`).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns two values: x0, rax or a0, then x1, rdx or a1.
- Argument order: `store`, `node`.

### Reference

- `lean/Reference/LanternReference/GetMaxPayloadGasLimit.lean`: `Lantern.Reference.GetMaxPayloadGasLimit.spec` backed by `EthLib.Consensus.Store.getMaxPayloadGasLimit` (`getMaxPayloadGasLimit_eq_expectedResult`), with `Lantern.Reference.GetMaxPayloadGasLimit.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_get_max_payload_gas_limit.Equal`): `Lantern.X86_64.lantern_get_max_payload_gas_limit.{equal, return_limit, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 9 * a.node + 24`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_get_max_payload_gas_limit.Equal`): `Lantern.ARM64.lantern_get_max_payload_gas_limit.{equal, return_limit, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 10 * a.node + 26`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_get_max_payload_gas_limit.Equal`): `Lantern.RISCV64.lantern_get_max_payload_gas_limit.{equal, return_limit, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 11 * a.node + 29`, `stackBound = 0`).

## Function `lantern_is_bid_compatible_with_head`

Gloas bid compatibility decision for a resolved head. The [EthLib operation](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Gossip/Bid.lean) is `Store.isBidCompatibleWithHead`.

### Signature

```
lantern_is_bid_compatible_with_head(query, answer) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `query` | input | Eight little-endian u64 flags in order, parent root match, parent hash match, adjacent slot, late head, proposer equivocation, head root match, build on full and head hash match |
| `answer` | output | u64 flag |

### Caller must

- Supply a stable 64-byte query and an exclusive disjoint writable eight-byte answer. Align both to eight bytes and keep both extents in address space. The initial answer bytes are arbitrary.
- Encode each flag as 0 or 1. Resolve the current head, its block and the block's signed bid. Compare the incoming parent block root to the head block's parent root and the incoming parent hash to the head bid's parent hash.
- If both match, check the successor of the head slot and compare it to the incoming slot. For adjacent slots, supply the late flag and, unless already late, the result of [proposer equivocation](fork-choice.md#function-lantern_is_proposer_equivocation).
- Otherwise compare the incoming parent block root with the head root. On a match supply the [build on full](fork-choice.md#function-lantern_should_build_on_full) decision. A full build also requires comparing the incoming parent hash to the head bid's block hash. Unused flags may take either value.
- Handle missing store data and successor overflow before the call.
- Establish the core entry, return, stack and image conditions. All query fields and addresses are public.

### Returns

- `LANTERN_OK`.

### Function does

- If the bid targets both the parent block and its payload, writes 1 only for the next slot after a late or equivocating head. Otherwise accepts only the head root with the head payload hash on a full build or the parent payload hash on an empty build. Writes 0 on incompatibility.

### Function never

- Reads the old answer, modifies the query or writes outside the answer.
- Calls another function or the OS, or retains a pointer.

### Limits

The stack bound is eight bytes on x86-64 including the return address and zero on ARM64 and RISC-V.

### ABI

The local L0 symbol `lantern_is_bid_compatible_with_head` uses the core pointer arguments `query`, `answer` in that order and returns a status.

### Reference

The [reference and agreement theorem](../../lean/Reference/LanternReference/IsBidCompatibleWithHead.lean) use the pinned EthLib `Store.isBidCompatibleWithHead`. Under successful lookups and checked arithmetic, `agrees` proves the decision from the individual comparisons and lookup facts. The reorg path takes priority even when both root comparisons are true.

### Proofs

- The `equal` proofs cover status, answer, core ABI, effects, memory accesses and a 22-instruction bound. The registered statements include non-vacuity and public memory and control traces for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_is_bid_compatible_with_head/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_is_bid_compatible_with_head/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_is_bid_compatible_with_head/Statement.lean).
- The [linked checker](../../tests/runner/check_is_bid_compatible_with_head_linked.py) checks the body, argument addresses, destination, status check and answer test in the Gloas bid validator. The [full-head](../../tests/runner/check_should_build_on_full_linked.py) and [vote](../../tests/runner/check_payload_vote_linked.py) checks bind the calls that supply the build decision.
- The caller separately establishes the query facts and handles lookup failures. The loader preserves the checked code and placements. Scalar Sail execution uses the modeled RAM window. The harness checks x87 control and ARM64 FPCR outside the modeled state. The traces make no physical timing claim.

### Test vectors

The [generator](../../tests/generator/is_bid_compatible_with_head.py) enumerates all 256 inputs. The [Lean runner](../../tests/runner/lean/IsBidCompatibleWithHeadVectors.lean) checks the decisions. The [ABI harness](../../tests/runner/is_bid_compatible_with_head.c) exercises each body at both page edges and at an interior offset with guarded input and output pages and full-page comparisons.

### Performance

The validator reuses its existing frame. It rebuilds the best bid key on the path that commits a valid bid. The measurements below exercise the changed decision path up to the first incompatible comparison or a deliberately mismatched RANDAO mix. They exclude the final update. The workload uses a mainnet scalar store with a slot-zero parent, a slot-one head and a slot-two bid, with a third block for the equivocation fixture. Results are median nanoseconds per complete validator call and observed ranges for 12 warmed pairs in alternating order, 30,000 calls per sample on Linux x86-64 core 12. The new interface costs up to 1.333 ns per call in these medians.

| Case | Previous interface | Pointer and status interface |
|---|---|---|
| Empty build, parent hash | 49.109 (48.539–73.071) | 48.910 (48.790–72.980) |
| Full build, head hash | 70.415 (69.958–70.701) | 71.370 (70.836–71.879) |
| Empty build, head hash | 47.820 (47.322–48.123) | 48.027 (47.828–48.463) |
| Late reorg | 48.155 (47.777–48.449) | 49.039 (48.824–50.481) |
| Timely reorg | 48.243 (47.306–49.154) | 49.576 (48.810–52.250) |
| Equivocation | 50.323 (50.169–50.612) | 51.011 (50.868–52.169) |
| Nonadjacent reorg | 46.423 (45.976–47.214) | 47.644 (46.845–48.986) |
| Different payload | 46.745 (46.414–47.027) | 47.481 (47.283–47.904) |

The synthetic maximum-slot reorg is a correctness case outside the timing table. Checked addition gives the overflow result before the slot comparison.

## Function `lantern_verify_block_body_operation_limits`

Checks the operation counts in a Gloas block body received through gossip.

### Signature

```
lantern_verify_block_body_operation_limits(body) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `body` | input | pointer to `BeaconBlockBody` of gloas |

### Returns

- Return `LANTERN_OK` (0) if all checked counts are within bounds. Return `LANTERN_GOSSIP_REJECT` (45) on the first excessive count.

### Caller must

- Supply a public eight-byte-aligned address for the fixed part of the Gloas container. Establish a readable non-wrapping extent of 512 bytes for mainnet or 456 bytes for minimal independently of embedded lengths. Keep it live and synchronize conflicting accesses through return.
- All count words and the preset are public. The counts may be arbitrary little-endian unsigned 64-bit values.

### Function does

- Read the counts for proposer slashings, attester slashings, attestations, deposits, voluntary exits, BLS-to-execution changes and payload attestations in that order, at byte offsets 216, 232, 248, 264, 280, 456 and 488 on mainnet. The last two offsets are 400 and 432 on minimal.
- Apply inclusive limits of 16, 1, 8, 0, 16, 16, 4, respectively. The deposit count must be zero in Gloas. No list data is dereferenced.

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_verify_block_body_operation_limits`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `body`.
- The argument arrives in rdi on x86-64, x0 on ARM64 or a0 on RISC-V. The status is an unsigned 64-bit word in rax, x0 or a0 respectively.

### Reference

- [`BlockBodyOperationLimits.spec`](../../lean/Reference/LanternReference/BlockBodyOperationLimits.lean) recovers the list bounds from pinned ETHLIB [Gloas container types](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Containers/Block.lean). The memory reference uses only the count words, including when an invalid count prevents construction of a typed list.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_verify_block_body_operation_limits/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_verify_block_body_operation_limits/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_verify_block_body_operation_limits/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The execution trace can depend on the public counts. The caller establishes placement, lifetime and access requirements. The loader preserves the linked code, mappings and ISA profile.
- The [linked checks](../../tests/runner/check_gossip_limits_linked.py) bind the input setup, call, status test and leaf instructions to both presets. The [vectors](../../tests/runner/gossip_limits.c) cover all combinations of over-limit fields and boundary values, with read-only input and guarded pages.

## Function `lantern_verify_execution_requests_limits`

Checks the parent execution request counts in Gloas block gossip.

### Signature

```
lantern_verify_execution_requests_limits(execution_requests) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `execution_requests` | input | pointer to `ExecutionRequests` of gloas |

### Returns

- Return `LANTERN_OK` (0) if all checked counts are within bounds. Return `LANTERN_GOSSIP_REJECT` (45) on the first excessive count.

### Caller must

- Supply a public eight-byte-aligned address for the fixed part of the Gloas container. Establish a readable non-wrapping extent of 88 bytes for either preset independently of embedded lengths. Keep it live and synchronize conflicting accesses through return.
- All count words and the preset are public. The counts may be arbitrary little-endian unsigned 64-bit values.

### Function does

- Read the counts for withdrawals, consolidations, builder deposits and builder exits in that order, at byte offsets 32, 48, 64 and 80.
- Apply inclusive limits of 16, 2, 64, 16, respectively. The Gloas deposit request list has no count limit in its ETHLIB type. No list data is dereferenced.

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_verify_execution_requests_limits`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `execution_requests`.
- The argument arrives in rdi on x86-64, x0 on ARM64 or a0 on RISC-V. The status is an unsigned 64-bit word in rax, x0 or a0 respectively.

### Reference

- [`ExecutionRequestsLimits.spec`](../../lean/Reference/LanternReference/ExecutionRequestsLimits.lean) recovers the list bounds from pinned ETHLIB [Gloas container types](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Containers/Requests.lean). The memory reference uses only the count words, including when an invalid count prevents construction of a typed list.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_verify_execution_requests_limits/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_verify_execution_requests_limits/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_verify_execution_requests_limits/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The execution trace can depend on the public counts. The caller establishes placement, lifetime and access requirements. The loader preserves the linked code, mappings and ISA profile.
- The [linked checks](../../tests/runner/check_gossip_limits_linked.py) bind the input setup, call, status test and leaf instructions to both presets. The [vectors](../../tests/runner/gossip_limits.c) cover all combinations of over-limit fields and boundary values, with read-only input and guarded pages.

## Function `lantern_verify_attestation_payload_status`

Check the Gloas attestation payload after resolving the attested block.

### Signature

```
lantern_verify_attestation_payload_status(node, data, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `node` | input | Pointer to the first 280 bytes of the resolved block node |
| `data` | input | Pointer to the 16-byte slot and index prefix of `AttestationData` |
| `out` | output | Pointer to a little-endian u64 gossip result |

### Returns

- `LANTERN_OK` (0) for every completed check. Read the validation outcome from `out`.

### Caller must

- Resolve `data.beacon_block_root` to the corresponding node. Validate the Gloas index before using this check for gossip.
- Supply eight-byte aligned readable inputs and an exclusive writable output disjoint from the inputs, code, constants and callee stack. Use public data and little-endian u64 fields.
- Supply the block slot at node offset 64, payload status at 208 and verified flag at 272. Supply the vote slot at data offset 0 and index at 8.

### Function does

- Write 0 for index zero. Otherwise reject a same-slot vote. For a different slot, only index one needs a payload check. Other indices yield 0 here.
- Ignore an unseen envelope (zero verified flag) before checking status. Ignore an optimistic payload (tag 2), reject an invalidated payload (tag 1), and otherwise write 0.
- Encode ignore as `LANTERN_GOSSIP_IGNORE` (44) and reject as `LANTERN_GOSSIP_REJECT` (45).

### Function never

- Reads the previous output, writes outside it, retains pointers, calls another function or makes an OS call.

### Effects

- No external effects.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.
- At most 21 instructions on x86-64, 19 on ARM64 and 18 on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_verify_attestation_payload_status`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes on ARM64 are x0 and x3 to x5, on x86-64 rax, rcx and r8, and on RISC-V a0 and t0 to t2.
- Argument order: `node`, `data`, `out`.

### Reference

- The [reference](../../lean/Reference/LanternReference/VerifyAttestationPayloadStatus.lean) proves agreement with ETHLIB's `attestationPayloadOutcome` given successful block lookup. The [vectors](../../tests/generator/verify_attestation_payload_status.py) exercise all seven paths. [Lean](../../tests/runner/lean/VerifyAttestationPayloadStatusVectors.lean) checks both presets and the [runner](../../tests/runner/verify_attestation_payload_status.c) checks output, input guards and preserved registers.

### Proofs

- The expected `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_verify_attestation_payload_status/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_verify_attestation_payload_status/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_verify_attestation_payload_status/Statement.lean) cover the outcome, frame, bounded execution and public traces.
- The [linked checker](../../tests/runner/check_verify_attestation_payload_status_linked.py) binds the helper body and both Gloas gossip call sites.

## Function `lantern_seen_add_bits`

Appends a SeenBits entry to seen.

### Signature

```
lantern_seen_add_bits(seen, selector, root, bits) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `seen` | state | [`Seen`](#type-seen) |
| `selector` | input | Four consecutive u64 words holding kind, a, b and bit length |
| `root` | input | Bytes32 |
| `bits` | input | Packed SSZ bits, excluding the delimiter |

### Caller must

- Supply a valid Seen with room for another SeenBits record.
- Provide at most 2048 packed bits in little-endian bit order, rounding the byte length up and clearing unused high bits in the last byte.
- Align all pointers to 8 bytes and keep seen disjoint from the inputs.

### Function does

- Appends kind, root, a, b, length and the packed bits to the SeenBits table. Clears the rest of the 256-byte payload.
- Increments the bit record count and preserves all other bytes of seen outside the new record.
- Returns `LANTERN_OK`.

### Function never

- Calls another function.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_seen_add_bits`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `seen`, `selector`, `root`, `bits`.

### Proofs

The registered `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_seen_add_bits/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_seen_add_bits/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_seen_add_bits/Statement.lean).

## Function `lantern_seen_add_key`

Append a four-word numeric gossip key in the Seen table.

### Signature

```
lantern_seen_add_key(seen, key) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `seen` | state | One [Seen](#type-seen) including its backing storage |
| `key` | input | One [SeenKey](#type-seenkey) with four consecutive u64 fields |

### Returns

- `LANTERN_OK` (0) on completion.

### Caller must

- Supply borrowed, eight-byte aligned pointers and stable readable inputs. All spans must fit the address space and be canonical on x86-64. Give the function exclusive access to writable storage, disjoint from all inputs, code, constants and stack.
- Supply a valid Seen layout. Every occupied index slot holds a one-based position in the key array. Every key is reachable from its home slot by linear probing before an empty slot. Each probe reaches an empty slot within the index length.
- Reserve space for another 32-byte key.
- All inputs and accesses are public. Probes reveal the collision chain.

### Function does

- Append the four words, increment the key count and write the new one-based position to the first empty slot in the probe chain. The caller handles duplicate suppression.

### Function never

- Changes any other bytes, retains a pointer, calls a function or makes an OS call.

### Limits

- At most one pass over the index. Stack use is eight bytes on x86-64 including the return address and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_seen_add_key`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `seen`, `key`.

### Proofs

- [x86_64](../../lean/Proofs/LanternProofs/X86_64/lantern_seen_add_key/Equal.lean) takes at most `24 + 24 * index_slots` instructions.
- [arm64](../../lean/Proofs/LanternProofs/ARM64/lantern_seen_add_key/Equal.lean) takes at most `24 + 24 * index_slots` instructions.
- [riscv64](../../lean/Proofs/LanternProofs/RISCV64/lantern_seen_add_key/Equal.lean) takes at most `32 + 24 * index_slots` instructions.
- The [reference](../../lean/Reference/LanternReference/SeenProbe.lean) relates the appended key to pinned ETHLIB gossip set membership. Only the new row, key count and first empty slot can change.

## Function `lantern_seen_bits_room`

Compute how many further 320-byte SeenBits records fit before the block region.

### Signature

```
lantern_seen_bits_room(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | Pointer to the 24 bytes beginning at byte 24 of [Seen](#type-seen) |
| `out` | output | Pointer to one writable little-endian u64 |

The view contains three little-endian u64 words in order. They give the bit region offset, the used bit record count and the block region offset. Both offsets are relative to the enclosing Seen.

### Returns

- `LANTERN_OK` (0) after publishing the room.

### Caller must

- Supply a valid Seen, independently establish its extent, and keep the view readable and stable throughout the call. The keys fit before the bits, and used bit records fit before the block region. See the [geometry predicate](../../lean/Reference/LanternReference/SeenBitsRoom.lean) for the other part bounds.
- Align both pointers to eight bytes. Keep the output disjoint from Seen, code, constants and the callee stack. Hold exclusive write access to the output until return.
- Meet the core ABI entry and return conditions. The geometry, pointers and free count are public.

### Function does

- Divides the gap between offsets by 320, rounding down, and subtracts the used count. The result is the largest number of additional complete records that fit.
- Replaces all eight output bytes. A full bit region produces zero.

### Function never

- Reads a key or a bit record.
- Writes outside the output word, calls another function, makes an OS call or retains a pointer.

### Effects

- No external effects. The enclosing Seen stays unchanged.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.
- Retired instructions including return: 9 on x86-64 and 10 on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_seen_bits_room`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `view`, `out`.

### Reference

- [ETHLIB Seen](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Gossip/Seen.lean) defines the logical gossip state. The [adapter](../../lean/Reference/LanternReference/SeenBitsRoom.lean) uses Lantern's local byte layout and ETHLIB checked subtraction and division.
- The [independent generator](../../tests/generator/seen_bits_room.py) exercises capacity boundaries and padding. The [Lean replay](../../tests/runner/lean/SeenBitsRoomVectors.lean) and [guarded runner](../../tests/runner/seen_bits_room.c) consume the same vectors.

### Proofs

- The expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_seen_bits_room/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_seen_bits_room/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_seen_bits_room/Statement.lean) cover status, output, memory accesses, frame, modeled ABI, instruction bounds and two-run traces.
- The [linked checker](../../tests/runner/check_seen_bits_room_linked.py) verifies each fork's call destinations, view displacement, output location, reload and exact body. Enclosing gossip functions have separate proof obligations.
- The models omit x87 control state and ARM64 FPCR. RISC-V assumes scalar Sail RAM and a mapped two-byte fetch margin beyond the 24-byte body. The loader supplies executable mappings.

## Function does

- Returns the free SeenBits entries.

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_seen_bits_room`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes, on ARM64 and x86-64: x0 to x3; rax, rcx, rdx.
- Argument order: `seen`.

## Function `lantern_seen_find_block`

Find the first SeenBlock with a given root.

### Signature

```
lantern_seen_find_block(table, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | pointer to the SeenBlock table |
| `query` | input | pointer to a 32-byte root followed by two little-endian u64 words (count and byte stride) |
| `out` | output | pointer to a little-endian u64 index |

### Returns

- Returns `LANTERN_OK` (0) whether the root was found or missing.

### Caller must

- Supply a readable table and query and a writable output word for the call.
  Derive the query count and stride from the actual extent of the table.
  Keep the output separate from the code and the return address.
  Synchronize access through return. The roots and layout are public.

### Function does

- Compares the leading 32 bytes of each row in order and stops at the first match.
  The SeenBlock callers use a 48-byte stride.
- Writes its zero-based index or 2^64 - 1 if no row matches, including an empty table.
- Returns OK. The caller computes the entry address only for a matching index.

### Function never

- Calls another function.
- Writes outside the output word.
- Makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- Each pointer is 8-byte aligned. The table has count rows of the indicated
  stride, a multiple of eight and at least 32 bytes for a nonempty table.
  The ranges fit in the address space and the output overlaps neither input.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_seen_find_block`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns the status in x0, rax or a0.
- Registers it changes on ARM64 are x0 and x9 to x12, on x86-64 rax, rdi, rcx and r8, and on RISC-V a0 and t0 to t3.
- Argument order: `table`, `query`, `out`.

### Reference

- [`SeenFindBlock.spec`](../../lean/Reference/LanternReference/SeenFindBlock.lean) uses the [shared first-match search](../../lean/Reference/LanternReference/RootLookup.lean).
  The proof relates four word comparisons to equality on [ETHLIB roots](../../lean/Reference/LanternReference/ConsensusEquality.lean).
  The table layout belongs to Lantern.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_seen_find_block/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_seen_find_block/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_seen_find_block/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace depends on the public root and table. The caller establishes the memory and lifetime conditions. The loader preserves the linked instructions and ISA profile.
- The [linked checks](../../tests/runner/check_root_lookup_linked.py) cover each direct call and the three-pointer argument setup. [Vectors](../../tests/runner/root_lookup.c) exercise empty tables, missing and duplicate roots and differences at all 256 bit positions.

## Function `lantern_seen_find_header`

Find the first SeenHeader with a given root.

### Signature

```
lantern_seen_find_header(table, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | pointer to the SeenHeader table |
| `query` | input | pointer to a 32-byte root followed by a little-endian u64 giving the occupied table length in bytes |
| `out` | output | pointer to a little-endian u64 byte offset |

### Returns

- Returns `LANTERN_OK` (0) whether the root was found or missing.

### Caller must

- Supply a readable table and query and a writable output word for the call.
  Supply a complete sequence of SeenHeader entries. Obtain the occupied length from Seen.header_bytes and validate it against the accessible extent.
  Keep the output separate from the code and the return address.
  Synchronize access through return. The roots and layout are public.

### Function does

- Compares the leading 32 bytes of each row in order and stops at the first match.
  Advance by 64 bytes plus the little-endian size at byte 64 of each unmatched entry.
- Writes the byte offset relative to the table or 2^64 - 1 if no row matches, including an empty table.
- Returns OK. The caller computes the entry address only for a matching offset.

### Function never

- Calls another function.
- Writes outside the output word.
- Makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- Each pointer is 8-byte aligned. Each entry holds two 32-byte roots and a header
  of at least eight bytes including its size word. The header size is a multiple of eight.
  The empty sequence takes zero bytes. For n entries the instruction bounds are
  25*n + 8 on ARM64, 19*n + 7 on x86-64 and 23*n + 7 on RISC-V.
  The ranges fit in the address space and the output overlaps neither input.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_seen_find_header`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns the status in x0, rax or a0.
- Registers it changes on ARM64 are x0 and x9 to x12, on x86-64 rax, rdi, rcx and r8, and on RISC-V a0 and t0 to t3.
- Argument order: `table`, `query`, `out`.

### Reference

- [`SeenFindHeader.spec`](../../lean/Reference/LanternReference/SeenFindHeader.lean) searches a sequence of public record boundaries checked against the sizes decoded with ETHLIB.
  The proof relates four word comparisons to equality on [ETHLIB roots](../../lean/Reference/LanternReference/ConsensusEquality.lean).
  The table layout belongs to Lantern.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_seen_find_header/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_seen_find_header/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_seen_find_header/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace depends on the public root and table. The caller establishes the memory and lifetime conditions. The loader preserves the linked instructions and ISA profile.
- The [linked checks](../../tests/runner/check_seen_find_header_linked.py) cover each direct call and the three-pointer argument setup. [Vectors](../../tests/runner/seen_find_header.c) exercise constant and varying record lengths, empty tables, missing and duplicate roots and differences at all 256 bit positions.

## Function `lantern_seen_find_key`

Look up a four-word numeric gossip key in the Seen table.

### Signature

```
lantern_seen_find_key(seen, key, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `seen` | input | One [Seen](#type-seen) including its backing storage |
| `key` | input | One [SeenKey](#type-seenkey) with four consecutive u64 fields |
| `out` | output | One u64 flag |

### Returns

- `LANTERN_OK` (0) on completion.

### Caller must

- Supply borrowed, eight-byte aligned pointers and stable readable inputs. All spans must fit the address space and be canonical on x86-64. Give the function exclusive access to writable storage, disjoint from all inputs, code, constants and stack.
- Supply a valid Seen layout. Every occupied index slot holds a one-based position in the key array. Every key is reachable from its home slot by linear probing before an empty slot. Each probe reaches an empty slot within the index length.
- All inputs and accesses are public. Probes reveal the collision chain and the matching prefix of each candidate.

### Function does

- Probe from the key hash, wrapping at the index length. Write one when all four words of a candidate match and zero at the first empty slot.

### Function never

- Changes any other bytes, retains a pointer, calls a function or makes an OS call.

### Limits

- At most one pass over the index. Stack use is eight bytes on x86-64 including the return address and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_seen_find_key`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `seen`, `key`, `out`.

### Proofs

- [x86_64](../../lean/Proofs/LanternProofs/X86_64/lantern_seen_find_key/Equal.lean) takes at most `24 + 24 * index_slots` instructions.
- [arm64](../../lean/Proofs/LanternProofs/ARM64/lantern_seen_find_key/Equal.lean) takes at most `24 + 24 * index_slots` instructions.
- [riscv64](../../lean/Proofs/LanternProofs/RISCV64/lantern_seen_find_key/Equal.lean) takes at most `32 + 24 * index_slots` instructions.
- The [reference](../../lean/Reference/LanternReference/SeenProbe.lean) decodes the key words with pinned ETHLIB byte order and relates membership to ETHLIB’s numeric gossip sets.

## Function `lantern_seen_index`

The `index` of seen from its keys.

### Signature

```
lantern_seen_index(seen) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `seen` | state | [`Seen`](#type-seen) |

### Returns

- `LANTERN_OK`, always.

### Caller must

- Supply the aligned Seen extent with its documented offsets, lengths and key capacity. The index slots may contain arbitrary bytes.

### Function does

- Empties every slot of the `index`, then writes the position + 1 of each key, in key order, to the first empty slot of its hash (Rules of `Seen`).
- Preserves all keys, lengths and bytes outside the index slots, including alignment padding.

### Function never

- Calls another function.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.
- Time: the slots, then one probe sequence per key, each visiting at most the number of slots.

### ABI

- Role: L0.
- Symbol: `lantern_seen_index`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes, on ARM64 and x86-64: x0 to x9; rax, rcx, rdx, rsi, r8 to r11.
- Argument order: `seen`.

### Proofs

The registered `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_seen_index/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_seen_index/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_seen_index/Statement.lean).

## Function `lantern_seen_key_room`

Compute how many further 32-byte SeenKey records fit before the SeenBits region.

### Signature

```
lantern_seen_key_room(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | Pointer to the 24 bytes beginning at byte 8 of [Seen](#type-seen) |
| `out` | output | Pointer to one writable little-endian u64 |

The view contains three little-endian u64 words in order. They give the key region offset, the used key count and the bit region offset. Both offsets are relative to the enclosing Seen.

### Returns

- `LANTERN_OK` (0) after publishing the room.

### Caller must

- Supply a valid Seen, independently establish its extent, and keep the view readable and stable throughout the call. The index fits before the keys, and used key records fit before the bits. Key capacity is below 2³¹. See the [geometry predicate](../../lean/Reference/LanternReference/SeenKeyRoom.lean) for the other part bounds.
- Align both pointers to eight bytes. Keep the output disjoint from Seen, code, constants and the callee stack. Hold exclusive write access to the output until return.
- Meet the core ABI entry and return conditions. The geometry, pointers and free count are public.

### Function does

- Divides the gap between offsets by 32, rounding down, and subtracts the used count. The result is the largest number of additional complete records that fit.
- Replaces all eight output bytes. A full key region produces zero.

### Function never

- Reads a key or a bit record.
- Writes outside the output word, calls another function, makes an OS call or retains a pointer.

### Effects

- No external effects. The enclosing Seen stays unchanged.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.
- Retired instructions including return: 7 on x86-64 and 9 on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_seen_key_room`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `view`, `out`.

### Reference

- [ETHLIB Seen](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Gossip/Seen.lean) defines the logical gossip state. The [adapter](../../lean/Reference/LanternReference/SeenKeyRoom.lean) uses Lantern's local byte layout and ETHLIB checked subtraction and division.
- The [independent generator](../../tests/generator/seen_key_room.py) exercises capacity boundaries and padding. The [Lean replay](../../tests/runner/lean/SeenKeyRoomVectors.lean) and [guarded runner](../../tests/runner/seen_key_room.c) consume the same vectors.

### Proofs

- The expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_seen_key_room/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_seen_key_room/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_seen_key_room/Statement.lean) cover status, output, memory accesses, frame, modeled ABI, instruction bounds and two-run traces.
- The [linked checker](../../tests/runner/check_seen_key_room_linked.py) verifies each fork's call destinations, view displacement, output location, reload and exact body. Enclosing gossip functions have separate proof obligations.
- The models omit x87 control state and ARM64 FPCR. RISC-V assumes scalar Sail RAM and a mapped two-byte fetch margin beyond the 18-byte body. The loader supplies executable mappings.

## Function does

- Returns the free SeenKey entries.

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_seen_key_room`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes, on ARM64: x0 to x2.
- Argument order: `seen`.

## Function `lantern_seen_superset`

is_non_strict_superset of the SeenBits of a key, for some bits.

### Signature

```
lantern_seen_superset(seen, selector, root, bits, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `seen` | input | [`Seen`](#type-seen) |
| `selector` | input | Four consecutive u64 words holding kind, a, b and bit length |
| `root` | input | Bytes32 |
| `bits` | input | Packed SSZ bits, excluding the delimiter |
| `out` | output | u64 inclusion flag |

### Caller must

- Supply a valid Seen with each stored bit length at most 2048.
- Provide the query bits in little-endian bit order, rounding the byte length up and clearing unused high bits in the last byte. A longer query is allowed.
- Align every pointer to 8 bytes and keep the output disjoint from all inputs.

### Function does

- Tests the prior bit lists for the same kind, root, a and b using ETHLIB's `isNonStrictSuperset` rule.
- Writes 1 when an equal-length prior list includes every set query bit, or 0 otherwise. Rows of another length are skipped.
- Returns `LANTERN_OK`.

### Function never

- Calls another function.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_seen_superset`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `seen`, `selector`, `root`, `bits`, `out`.

### Proofs

The registered `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_seen_superset/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_seen_superset/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_seen_superset/Statement.lean).

## Function `lantern_seen_find_root`

Find the first SeenRoot with a given 88-byte key.

### Signature

```
lantern_seen_find_root(table, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | pointer to the SeenRoot table |
| `query` | input | pointer to an 88-byte key followed by two little-endian u64 words (count and byte stride) |
| `out` | output | pointer to a little-endian u64 index |

### Returns

- Returns `LANTERN_OK` (0) whether the key was found or missing.

### Caller must

- Supply a readable table and query and a writable output word for the call.
  Derive the query count and stride from the actual extent of the table.
  Keep the output separate from the code and the return address.
  Synchronize access through return. The keys and layout are public.

### Function does

- Compares the leading 88 bytes of each row in order and stops at the first match.
  The SeenRoot callers use a 128-byte stride.
- Writes its zero-based index or 2^64 - 1 if no row matches, including an empty table.
- Returns OK. The caller computes the entry address only for a matching index.

### Function never

- Calls another function.
- Writes outside the output word.
- Makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- Each pointer is 8-byte aligned. The table has count rows of the indicated
  stride, a multiple of eight and at least 88 bytes for a nonempty table.
  The ranges fit in the address space and the output overlaps neither input.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_seen_find_root`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns the status in x0, rax or a0.
- Registers it changes on ARM64 are x0 and x9 to x12, on x86-64 rax, rdi, rcx and r8, and on RISC-V a0 and t0 to t3.
- Argument order: `table`, `query`, `out`.

### Reference

- [`SeenFindRoot.spec`](../../lean/Reference/LanternReference/SeenFindRoot.lean) uses [pinned ETHLIB scalars and roots](../../lean/Reference/LanternReference/ConsensusEquality.lean).
  The key consists of kind, slot, index and two roots in Lantern's SeenRoot layout.
  Callers temporarily use the keep and value words of a private stack entry for count and stride,
  then restore both words before processing the result.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_seen_find_root/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_seen_find_root/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_seen_find_root/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace depends on the public key and table. The caller establishes the memory and lifetime conditions. The loader preserves the linked instructions and ISA profile.
- The [linked checks](../../tests/runner/check_seen_find_root_linked.py) cover each direct call and the three-pointer argument setup. [Vectors](../../tests/runner/seen_find_root.c) exercise empty tables, missing and duplicate keys and differences at all 704 bit positions.

## Function `lantern_seen_add_root`

Appends a `SeenRoot` entry to seen.

### Signature

```
lantern_seen_add_root(seen, entry) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `seen` | state | [`Seen`](#type-seen) |
| `entry` | input | [`SeenRoot`](#type-seenroot) |

### Caller must

- Supply separate, 8-byte-aligned spans for the entire live `Seen` allocation and the 128-byte entry. The public offset and count must match the roots descriptor at offsets 96 and 104.
- The roots offset must be an 8-byte multiple at or above 112. The next complete row must fit before the headers offset at 56, within the allocation.

### Function does

- Copies the `SeenRoot__mem` bytes of `entry` after the last entry of the `roots` part, and adds 1 to its count. Returns `OK`. Leaves every other byte unchanged.

### Function never

- Calls another function.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.
- Executes 42 instructions on x86-64 and 41 on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_seen_add_root`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `seen`, `entry`.
- Returns status in rax on x86-64, x0 on ARM64 and a0 on RISC-V. Other scratch registers are rcx and rdx on x86-64, x2 through x5 on ARM64 and a2 through a5 on RISC-V.

### Reference

- The [reference](../../lean/Reference/LanternReference/SeenAddRoot.lean) uses ETHLIB little-endian decoding and encoding for the count and sixteen row words. The record layout and append operation are internal to Lantern.
- All fields are public. The sequence of addresses depends only on the pointers, roots offset and count. The caller is responsible for memory lifetime and capacity.

### Proofs

- The expected `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_seen_add_root/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_seen_add_root/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_seen_add_root/Statement.lean) cover the whole row, the incremented count, the memory frame and bounded execution.
- The [linked checker](../../tests/runner/check_seen_add_root_linked.py) binds the Fulu and Gloas implementations and verifies both arguments at each direct call. The [vectors](../../tests/generator/seen_add_root.py) exercise all 1024 row bits, including padding, and mixed patterns. The [reference runner](../../tests/runner/lean/SeenAddRootVectors.lean) checks both presets and the [binary runner](../../tests/runner/seen_add_root.c) checks the full writable page, guards and ABI.

## Function `lantern_seen_root_room`

Compute how many further 128-byte SeenRoot records fit before the header region.

### Signature

```
lantern_seen_root_room(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | Pointer to the 56 bytes beginning at byte 56 of [Seen](#type-seen) |
| `out` | output | Pointer to one writable little-endian u64 |

The leaf reads three little-endian u64 words. The header offset is at byte 0, the root offset at byte 40 and the used root count at byte 48 of the view. Both offsets are relative to the enclosing Seen.

### Returns

- `LANTERN_OK` (0) after publishing the room.

### Caller must

- Supply a valid Seen, independently establish its extent, and keep the view readable and stable throughout the call. The blocks fit before the roots, and used root records fit before the header region. See the [geometry predicate](../../lean/Reference/LanternReference/SeenRootRoom.lean) for the other part bounds.
- Align both pointers to eight bytes. Keep the output disjoint from Seen, code, constants and the callee stack. Hold exclusive write access to the output until return.
- Meet the core ABI entry and return conditions. The geometry, pointers and free count are public.

### Function does

- Divides the gap between offsets by 128, rounding down, and subtracts the used count. The result is the largest number of additional complete records that fit.
- Replaces all eight output bytes. A full root region produces zero.

### Function never

- Reads a root record or a header payload.
- Writes outside the output word, calls another function, makes an OS call or retains a pointer.

### Effects

- No external effects. The enclosing Seen stays unchanged.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.
- Retired instructions including return: 7 on x86-64 and 9 on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_seen_root_room`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `view`, `out`.

### Reference

- [ETHLIB Seen](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Gossip/Seen.lean) defines the logical gossip state. The [adapter](../../lean/Reference/LanternReference/SeenRootRoom.lean) uses Lantern's local byte layout and ETHLIB checked subtraction and division.
- The [independent generator](../../tests/generator/seen_root_room.py) exercises capacity boundaries and padding. The [Lean replay](../../tests/runner/lean/SeenRootRoomVectors.lean) and [guarded runner](../../tests/runner/seen_root_room.c) consume the same vectors.

### Proofs

- The expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_seen_root_room/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_seen_root_room/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_seen_root_room/Statement.lean) cover status, output, memory accesses, frame, modeled ABI, instruction bounds and two-run traces.
- The [linked checker](../../tests/runner/check_seen_root_room_linked.py) verifies the Fulu and Gloas call destinations, view displacement, output location, reload and exact body. Enclosing gossip functions have separate proof obligations.
- The models omit x87 control state and ARM64 FPCR. RISC-V assumes scalar Sail RAM and a mapped two-byte fetch margin beyond the 18-byte body. The loader supplies executable mappings.

## Function does

- Returns the count of `SeenRoot` entries the `roots` part has room for after its last entry.

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_seen_root_room`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `seen`.

## Function `lantern_verify_signed`

lantern_verify_with_domain with get_domain of a state.

### Signature

```
lantern_verify_signed(state, domain_type, epoch, type, object, pubkey, signature, scratch) -> (status, valid)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `domain_type` | input | u32 in a register |
| `epoch` | input | u64 in a register |
| `type` | input | the asm-ssz descriptor of `object` |
| `object` | input | the signed object |
| `pubkey` | input | 48 bytes |
| `signature` | input | 96 bytes |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |

### Returns

- The statuses of lantern_get_domain and lantern_verify_with_domain; the second value is 1 when the signature holds.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- Computes get_domain(state, domain_type, epoch), then calls lantern_verify_with_domain.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_verify_signed`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- On x86-64, `signature` and `scratch` are the two stack arguments.
- It returns two values: x0, rax or a0, then x1, rdx or a1.
- Argument order: `state`, `domain_type`, `epoch`, `type`, `object`, `pubkey`, `signature`, `scratch`.

## Function `lantern_sig_find`

Looks up a signature check by its complete input bytes.

### Signature

```
lantern_sig_find(table, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | [SigTable](block-processing.md#type-sigtable), through its used entries |
| `query` | input | u64 key count, 32-byte message, 96-byte signature, then the ordered 48-byte keys |
| `out` | output | u64 answer |

### Returns

- `LANTERN_OK`. The answer is the first matching 0 or 1, or 2^64 − 1 for a miss.

### Caller must

- Supply 8-byte aligned, non-wrapping buffers and keep the output separate from both inputs.
- Establish both readable extents independently. The table has a 16-byte header followed by exactly `used` bytes of complete entries of `168 + 48 * keys` bytes each. The query occupies `136 + 48 * count` bytes. Keep both inputs stable through return.
- The caller supplies public cache entries and public signature inputs. It owns the accuracy of any cached answer. A null cache bypasses the lookup.

### Function does

- Skip entries with a different key count or a validity word above one. Compare the message, signature and keys byte for byte. Ignore the stored message descriptor. Stop at the first known match.

### Function never

- Writes outside `out`, calls another function, performs an OS operation or retains a pointer.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.
- At most `8 * (used + 3)` modeled instructions.

### ABI

- Role: L0.
- Symbol: `lantern_sig_find`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `table`, `query`, `out`.

### Reference

- [ETHLIB word decoding and first-match lookup](../../lean/Reference/LanternReference/SigFind.lean), [guarded vectors](../../tests/generator/sig_find.py) and [linked caller checks](../../tests/runner/check_sig_find_linked.py).
- The [shared proof](../../lean/Proofs/LanternProofs/SigFind.lean) bounds both loops. See the `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_sig_find/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_sig_find/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_sig_find/Statement.lean).

## Function `lantern_verify_signed_cached`

lantern_verify_signed, with the answer of a SigTable when it holds the check.

### Signature

```
lantern_verify_signed_cached(state, domain_type, epoch, type, object, key, signature, scratch, cache) -> status, valid
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `domain_type` | input | u32 in a register |
| `epoch` | input | u64 in a register |
| `type` | input | the asm-ssz type descriptor of `object` |
| `object` | input | a value of `type` |
| `key` | input | BLSPubkey |
| `signature` | input | BLSSignature |
| `scratch` | scratch | `Scratch` |
| `cache` | input | `PubkeyCache`, or 0 |

### Returns

- As lantern_verify_signed: the status, and `valid` 1 or 0.

### Function does

- get_domain(state, domain_type, epoch) and compute_signing_root(object, domain), as lantern_verify_signed.
- For a nonzero cache, pack a count of one, the signing root, signature and key into 184 bytes. Pass its SigTable and this query to [lantern_sig_find](#function-lantern_sig_find) and propagate any error before reading the answer. Return a known answer directly. On a miss or with no cache, call lantern_verify_root_signature.
- Gives the result of lantern_verify_signed for every input: an entry answers only for the same bytes.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 304 bytes on x86-64 (return address included), 320 bytes on ARM64, 320 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_verify_signed_cached`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- `cache` is in x8, rax, t6; on x86-64 `signature` and `scratch` are the two stack arguments, as for lantern_verify_signed.
- `valid` is returned in x1, rdx, a1.
- Argument order: `state`, `domain_type`, `epoch`, `type`, `object`, `key`, `signature`, `scratch`, `cache`.

## Function `lantern_verify_with_domain`

bls.Verify of a public key, the signing root of an object under a domain, and a signature.

### Signature

```
lantern_verify_with_domain(domain, type, object, pubkey, signature, scratch) -> (status, valid)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `domain` | input | Bytes32 |
| `type` | input | the asm-ssz descriptor of `object` |
| `object` | input | the signed object |
| `pubkey` | input | 48 bytes |
| `signature` | input | 96 bytes |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |

### Returns

- The statuses of lantern_compute_signing_root and lantern_verify_root_signature; the second value is 1 when the signature holds.

### Function does

- Computes compute_signing_root(object, domain), then checks the signature with lantern_verify_root_signature.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_verify_with_domain`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns two values: x0, rax or a0, then x1, rdx or a1.
- Argument order: `domain`, `type`, `object`, `pubkey`, `signature`, `scratch`.

## Function `lantern_compressed_len`

The most bytes of the Snappy frames of a payload, by the spec's formula.

### Signature

```
lantern_compressed_len(n) -> (bytes, overflow)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `n` | input | u64 in a register |

### Caller must

- Pass `n` in the first integer argument register (`rax` on x86-64, `x0` on ARM64, `a0` on RISC-V) obeying the core ISA ABI (`ARCHITECTURE.md` section 6) with an aligned return address and valid caller frame.

### Function does

- Returns 32 + n + n // 6.
- Reports an overflow: ARM64 and x86-64 set the carry flag; RISC-V returns 1 in a1, else 0.

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_compressed_len`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- `n` is in x0 on ARM64, rax on x86-64 and a0 on RISC-V; the result comes back in the same register.
- Registers it changes, on ARM64, x86-64, RISC-V: x0, x9, x10; rax, rcx, rdx, r8; a0, a1, t0, t1.
- Argument order: `n`.

### Reference

- `EthLib` reference: `EthLib.Networking.ReqResp.maxCompressedLen` (`EthLib.Networking.ReqResp.Encoding`).
- Lean contract: `LanternReference.CompressedLen` (`Lantern.Reference.CompressedLen.spec`, `Lantern.Reference.CompressedLen.capacity`).

### Proofs

- Reference spec (`EthLib`-backed): `LanternReference.CompressedLen` (`Lantern.Reference.CompressedLen`).
- x86-64: `Lantern.X86_64.lantern_compressed_len.equal`, `publicTrace`, `nonVacuity` (`LanternProofs.X86_64.lantern_compressed_len.Equal`, `x86lean` `X86.step`).
- ARM64: `Lantern.ARM64.lantern_compressed_len.equal`, `publicTrace`, `nonVacuity` (`LanternProofs.ARM64.lantern_compressed_len.Equal`, `Arm64.Trusted.ISA`).
- RISC-V: `Lantern.RISCV64.lantern_compressed_len.equal`, `publicTrace`, `nonVacuity` (`LanternProofs.RISCV64.lantern_compressed_len.Equal`, Sail `LeanRV64D` `stepScalar`).
- Registered in `lean/verification-scope.json` under `equal.functions.lantern_compressed_len`.

## Function `lantern_next_fork_epoch`

Find the next digest epoch for the ENR.

### Signature

```
lantern_next_fork_epoch(epoch, config, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `epoch` | input | pointer to a little-endian u64 |
| `config` | input | pointer to a 1928-byte [`Config`](helpers.md#type-config) |
| `out` | output | pointer to a little-endian u64 |

### Caller must

- Align all three pointers to 8 bytes and keep the output disjoint from both inputs.
- The values of `config` are those of [Type Config](helpers.md#type-config); `NUMBER_OF_COLUMNS` is a preset value.

### Function does

- Write the least epoch strictly above `*epoch` among the forks from Altair through the object’s fork. From Fulu onward, also consider the first 32 entries of `BLOB_SCHEDULE` or the whole schedule if shorter, ignoring epochs before `FULU_FORK_EPOCH`.
- Write `FAR_FUTURE_EPOCH` if no such epoch exists. Return `OK`.

### Function never

- Calls another function.
- Writes outside the eight bytes at `out`.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_next_fork_epoch`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes: x0, x3 to x8 on ARM64, rax, rcx, rdi, r8 to r11 on x86-64, and a0, a3 to a7, t0 on RISC-V.
- Argument order: `epoch`, `config`, `out`.

## Function `lantern_compute_execution_block_hash`

compute_execution_block_hash of the gloas p2p spec: the keccak256 of the RLP of the execution block header that a payload describes.

### Signature

```
lantern_compute_execution_block_hash(payload, parent_beacon_block_root, execution_requests, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `payload` | input | `ExecutionPayload` of gloas |
| `parent_beacon_block_root` | input | Bytes32 |
| `execution_requests` | input | `ExecutionRequests` of gloas |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | Bytes32 |

### Returns

- `LANTERN_OK`: `out` holds the hash.
- `LANTERN_BUFFER_TOO_SMALL`: scratch has fewer bytes than Limits gives.

### Function does

- The 23 header fields in the spec's order: integers as RLP integers (big-endian with no leading zero byte, 0 as the empty string), byte fields as RLP strings, difficulty 0, nonce 8 zero bytes, `base_fee_per_gas` as a 256-bit integer.
- `ommers_hash` is keccak256 of `0xc0`, the RLP of the empty list.
- The transactions root and the withdrawals root: lantern_compute_ordered_trie_root; a withdrawal's value is the RLP of [index, validator_index, address, amount].
- `requests_hash`: SHA-256 of the SHA-256 of each element of get_execution_requests_list, joined.
- The packed requests list is temporary writable scratch. For each element the caller saves the packed length and next record address, slides the bytes toward the start of scratch by up to seven bytes to align them, then constructs a 24-byte header immediately before the aligned bytes. The header and slide use only the current record and retired scratch. All digest slots lie before the packed list. The final SHA call uses the aligned digest array, a separate length slot and the stack result. At both sites a nonzero SHA status returns immediately.
- The block access list hash: keccak256 of its bytes.
- Hashes with `crypto_keccak256` and `crypto_sha256` of asm-crypto.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 320 bytes on x86-64 (return address included), 320 bytes on ARM64, 320 bytes on RISC-V.
- For an unaligned request, the slide uses one byte-copy iteration per payload byte on x86-64, four instructions per byte on ARM64, and six on RISC-V.
- Scratch: the largest of 192 bytes; 32 + 16 × t + `TRIE_SCRATCH_FIXED` + the bytes of the longest transaction; 96 + 80 × w + `TRIE_SCRATCH_FIXED`; 192 + the size of the list lantern_get_execution_requests_list writes; 32 + the bytes of the block access list; 1074 + the bytes of `extra_data`; with t the transactions and w the withdrawals of the payload.

### ABI

- Role: L1.
- Symbol: `lantern_compute_execution_block_hash`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer.
- Argument order: `payload`, `parent_beacon_block_root`, `execution_requests`, `scratch`, `out`.

## Function `lantern_compute_ordered_trie_root`

compute_ordered_trie_root of the gloas p2p spec: the root of the Merkle Patricia Trie that maps `rlp(index)` to each value.

### Signature

```
lantern_compute_ordered_trie_root(items, count, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `items` | input | `count` pairs of u64: the address of a value's bytes and their count |
| `count` | input | u64 in a register, below 2^32 |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | Bytes32 |

### Returns

- `LANTERN_OK`: `out` holds the root.
- `LANTERN_BUFFER_TOO_SMALL`: scratch has fewer bytes than Limits gives.

### Function does

- Takes the keys in their byte order with no sort: `rlp(i)` for i from 1 to 127, then 0, then 128 and up, as each key of one byte is below `0x80`, `rlp(0)` is `0x80`, and a longer key starts with `0x81` and up.
- Builds each node of the trie as the Ethereum Yellow Paper (appendix D) defines it: a leaf or an extension holds the hex-prefix of its key nibbles; a branch holds 16 child references and an empty value, as no key is a prefix of another. A child of fewer than 32 bytes is its RLP; a larger one is the keccak256 of its RLP.
- The root is keccak256 of the root node's RLP; with no value, it is keccak256 of `0x80`.
- Builds the nodes with lantern_trie_node, from the root down.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 128 bytes on ARM64, 128 bytes on RISC-V, and lantern_trie_node at most `TRIE_DEPTH_MAX` (11) levels deep for fewer than 2^32 values.
- Scratch: `TRIE_SCRATCH_FIXED` + the bytes of the largest value.

### ABI

- Role: L1.
- Symbol: `lantern_compute_ordered_trie_root`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `items`, `count`, `scratch`, `out`.

## Function `lantern_trie_node`

The RLP of one node of the ordered trie of lantern_compute_ordered_trie_root: a leaf, an extension or a branch.

### Signature

```
lantern_trie_node(context, lo, hi, depth, at) -> (status, start, length)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `context` | input | the trie context on the stack of lantern_compute_ordered_trie_root: the items, the keys of one byte (min(count, 128)), the hash header in scratch, the end of scratch |
| `lo` | input | u64 in a register: the first sorted key of the node |
| `hi` | input | u64 in a register: one past the last sorted key of the node, above `lo` |
| `depth` | input | u64 in a register: the nibbles the node's keys share above it |
| `at` | output | the scratch bytes from which the node's RLP is written, up to the end of scratch |

### Returns

- `LANTERN_OK`: the second value is the address of the node's RLP, at or after `at`, and the third its length.
- `LANTERN_BUFFER_TOO_SMALL`: fewer than `TRIE_NODE_ROOM` bytes are left at `at`, or a leaf's value does not fit.

### Function does

- One key: a leaf, [the hex-prefix of the key's nibbles past `depth` with flag 2, the RLP of the value].
- More keys that share nibbles past `depth`: an extension, [the hex-prefix of those nibbles with flag 0, the reference of the node below them].
- Else a branch: the reference of the node of each nibble at `depth` (the empty string for a nibble with no key), then the empty string as its value.
- A child's reference is its RLP when it has fewer than 32 bytes, else `0xa0` and keccak256 of its RLP.
- Writes each child at the write position of its parent, so siblings use the same bytes.
- Calls itself for each child, at most `TRIE_DEPTH_MAX` levels.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 192 bytes on x86-64 (return address included), 192 bytes on ARM64, 192 bytes on RISC-V, for each level.
- Scratch: `TRIE_NODE_ROOM` bytes for each level below it, and 32 + the bytes of the largest value for a leaf.

### ABI

- Role: L0.
- Symbol: `lantern_trie_node`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns three values: x0, x1, x2 on ARM64; rax, rdx, rcx on x86-64; a0, a1, a2 on RISC-V.
- Argument order: `context`, `lo`, `hi`, `depth`, `at`.

## Function `lantern_trie_key`

The key at a sorted position of the ordered trie: `rlp(i)` for the index i.

### Signature

```
lantern_trie_key(query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `query` | input | two little-endian u64 words holding the sorted position and the number of single-byte keys |
| `out` | output | three little-endian u64 words holding the key, nibble count and original index |

### Returns

- Status 0 with all three output words set.

### Caller must

- Provide a readable 16-byte query and a disjoint writable 24-byte output, both 8-byte aligned and within the address space.
- Supply a position below 2^32 and a single-byte key count m from 1 through 128. In a nonempty ordered trie, m is min(count, 128) and the position is below count.

### Function does

- Maps the sorted position to its original index i. The first m positions name indices 1 through m − 1 and then 0. Every later position is its own index.
- Writes the ETHLIB RLP scalar encoding of i from bit 63 down, with zero low padding, followed by twice its byte length and i.
- The byte order of the keys: i from 1 to 127 (each the byte itself), then 0 (`0x80`), then 128 and up (`0x80` + n, then the n big-endian bytes of i).

### Function never

- Calls another function.
- Changes the query or writes outside the output.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_trie_key`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `query`, `out`.

### Reference

- [TrieKey](../../lean/Reference/LanternReference/TrieKey.lean) uses ETHLIB scalar RLP and big-endian byte decoding.

## Function `lantern_trie_hp`

The RLP string of the hex-prefix encoding of some nibbles of a key (Ethereum Yellow Paper, appendix C).

### Signature

```
lantern_trie_hp(query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `query` | input | four little-endian u64 words holding key, first nibble, end nibble and flag |
| `out` | output | two little-endian u64 words holding the encoded number and its byte count |

### Returns

- Status 0 with the RLP string and its exact length.

### Caller must

- Provide an 8-byte aligned readable 32-byte query and an 8-byte aligned writable 16-byte output. The two buffers are disjoint and fit the address space.
- Count nibbles from bit 63 of the key. Supply 0 ≤ first ≤ end ≤ 10. The longest key for an ordered trie with fewer than 2^32 entries is five bytes.
- Set the flag to 2 for a leaf or 0 for an extension.

### Function does

- Selects the nibbles from first up to but excluding end. An odd path puts its first nibble after flag + 1. An even path puts a zero after the flag.
- Encodes the compact bytes as an RLP string. A single compact byte encodes itself. Longer strings include the RLP length prefix.
- Writes the big-endian numeric value of the encoded string and the number of bytes to emit, including any leading zero. The caller writes that many bytes in big-endian order.

### Function never

- Calls another function or makes an OS call.
- Changes the query or writes outside the output.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_trie_hp`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `query`, `out`.

### Reference

- [TrieHp](../../lean/Reference/LanternReference/TrieHp.lean) uses ETHLIB hex-prefix packing and byte-string RLP.

## Function `lantern_rlp_head`

Encode the RLP length prefix for forward placement.

### Signature

```
lantern_rlp_head(request, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `request` | input | `RlpHeaderRequest` |
| `out` | output | `RlpHeaderOutput` |

### Returns

- `LANTERN_OK` for every well-formed request.

### Caller must

- Supply an initialized 16-byte request and a disjoint, exclusively writable 24-byte output, both aligned to eight bytes. Both buffers are public.
- Use a valid base. All unsigned 64-bit lengths are allowed. No payload storage is required.

### Function does

- Write the prefix ending at byte 23 of `out`. For lengths below 56 it consists of the base plus length. For longer payloads it consists of the base plus 55 plus the minimal byte width, followed by the length in big-endian order.
- Set the cursor to the number of prefix bytes. The string encoder copies them to its current position.

### Function never

- Reads the old output, touches payload memory, calls another function, retains a pointer or performs an OS operation.

### Effects

- Only the cursor and prefix bytes change. No state or scratch space is required.

### Limits

- At most eight length octets, nine header bytes and 64 modeled instructions.
- Stack of its own including return address is eight bytes on x86-64 and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_rlp_head`, local to the Gloas object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `request`, `out`.

### Reference

- [ETHLIB lengthPrefix](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Serialization/Rlp/Encode.lean) supplies the encoded bytes. The [contract](../../lean/Reference/LanternReference/RlpHead.lean) uses the [shared layout](../../lean/Reference/LanternReference/RlpHeader.lean).

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_rlp_head/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_rlp_head/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_rlp_head/Statement.lean) cover the result, frame, access bounds, ABI, effects, termination, public trace and non-vacuity.
- The caller supplies the memory and kind guarantees. The [binding check](../../tests/runner/check_rlp_header_linked.py) checks caller instructions and linked bodies. The isolated proof assumes the core execution environment and loaded image.

## Function `lantern_rlp_prefix`

Encode the RLP length prefix for backward placement.

### Signature

```
lantern_rlp_prefix(request, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `request` | input | `RlpHeaderRequest` |
| `out` | output | `RlpHeaderOutput` |

### Returns

- `LANTERN_OK` for every well-formed request.

### Caller must

- Supply an initialized 16-byte request and a disjoint, exclusively writable 24-byte output, both aligned to eight bytes. Both buffers are public.
- Use a valid base. All unsigned 64-bit lengths are allowed. No payload storage is required.

### Function does

- Write the prefix ending at byte 23 of `out`. For lengths below 56 it consists of the base plus length. For longer payloads it consists of the base plus 55 plus the minimal byte width, followed by the length in big-endian order.
- Set the cursor to the offset of the first prefix byte in the output. The trie and execution block encoders copy the prefix immediately before their payload.

### Function never

- Reads the old output, touches payload memory, calls another function, retains a pointer or performs an OS operation.

### Effects

- Only the cursor and prefix bytes change. No state or scratch space is required.

### Limits

- At most eight length octets, nine header bytes and 64 modeled instructions.
- Stack of its own including return address is eight bytes on x86-64 and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_rlp_prefix`, local to the Gloas object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `request`, `out`.

### Reference

- [ETHLIB lengthPrefix](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Serialization/Rlp/Encode.lean) supplies the encoded bytes. The [contract](../../lean/Reference/LanternReference/RlpPrefix.lean) uses the [shared layout](../../lean/Reference/LanternReference/RlpHeader.lean).

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_rlp_prefix/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_rlp_prefix/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_rlp_prefix/Statement.lean) cover the result, frame, access bounds, ABI, effects, termination, public trace and non-vacuity.
- The caller supplies the memory and kind guarantees. The [binding check](../../tests/runner/check_rlp_header_linked.py) checks caller instructions and linked bodies. The isolated proof assumes the core execution environment and loaded image.

## Function `lantern_rlp_uint`

The RLP of an integer.

### Signature

```
lantern_rlp_uint(value, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `value` | input | Pointer to one little-endian u64 |
| `out` | output | `RlpHeaderOutput` |

### Returns

- `LANTERN_OK` for every input value.

### Caller must

- Supply an initialized eight-byte input and a disjoint, exclusively writable 24-byte output, both aligned to eight bytes. Both buffers are public.

### Function does

- Encode zero as the empty string `0x80` and values from 1 through 127 as a single byte.
- For larger values, write `0x80` plus the minimal byte width followed by the value in big-endian order with no leading zero.
- End the encoding at byte 23 of `out` and set the cursor to its byte count. The block hash caller appends these bytes to its execution header.

### Function never

- Reads the old output, calls another function, retains pointers or performs an OS operation.

### Effects

- Only the byte count and encoded bytes change. The function uses no scratch buffer or persistent state.

### Limits

- At most nine encoded bytes and 64 modeled instructions.
- The stack including the return address uses eight bytes on x86-64 and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_rlp_uint`, local to the Gloas object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `value`, `out`.

### Reference

- The [contract](../../lean/Reference/LanternReference/RlpUint.lean) applies [ETHLIB RLP encoding](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Serialization/Rlp/Encode.lean) to `Item.scalar` of the input word.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_rlp_uint/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_rlp_uint/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_rlp_uint/Statement.lean) cover the result, frame, access bounds, ABI, effects, termination, public trace and non-vacuity.
- The caller supplies the memory guarantees. The [binding check](../../tests/runner/check_rlp_uint_linked.py) checks caller instructions and linked bodies. The isolated proof assumes the core execution environment and loaded image.

## Function `lantern_rlp_uint256`

The RLP of a 256-bit integer.

### Signature

```
lantern_rlp_uint256(value, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `value` | input | Pointer to a little-endian Uint256 |
| `out` | output | `RlpUint256Output` |

### Returns

- `LANTERN_OK` for every input value.

### Caller must

- Supply an initialized 32-byte input and a disjoint, exclusively writable 48-byte output, both aligned to eight bytes. Both buffers are public.

### Function does

- Encode zero as the empty string `0x80` and values from 1 through 127 as a single byte.
- For larger values, write `0x80` plus the minimal byte width followed by the value in big-endian order with no leading zero.
- End the encoding at byte 47 of `out` and set the cursor to its byte count. The block hash caller appends these bytes to its execution header.

### Function never

- Reads the old output, calls another function, retains pointers or performs an OS operation.

### Effects

- Only the byte count and encoded bytes change. The function uses no scratch buffer or persistent state.

### Limits

- At most 33 encoded bytes and 560 modeled instructions.
- The stack including the return address uses eight bytes on x86-64 and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_rlp_uint256`, local to the Gloas object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `value`, `out`.

### Reference

- The [contract](../../lean/Reference/LanternReference/RlpUint256.lean) applies [ETHLIB RLP encoding](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Serialization/Rlp/Encode.lean) to `Item.scalar` of the 32-byte input decoded by ETHLIB `ofLE`.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_rlp_uint256/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_rlp_uint256/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_rlp_uint256/Statement.lean) cover the result, frame, access bounds, ABI, effects, termination, public trace and non-vacuity.
- The caller supplies the memory guarantees. The [binding check](../../tests/runner/check_rlp_uint256_linked.py) checks caller instructions and linked bodies. The isolated proof assumes the core execution environment and loaded image.

## Function `lantern_rlp_string`

The RLP of a byte string.

### Signature

```
lantern_rlp_string(out, bytes, length) -> end_of_out
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `out` | output | `length` + 9 bytes at most, not overlapping `bytes` |
| `bytes` | input | `length` bytes |
| `length` | input | u64 in a register |

### Function does

- One byte below `0x80`: the byte itself.
- Else the header of lantern_rlp_head with base `0x80`, then the bytes (lantern_copy).
- Returns the address after the last byte written.

### Function never

- Writes memory but `out` and its own stack.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_rlp_string`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `out`, `bytes`, `length`.

## Function `lantern_keccak_at`

crypto_keccak256 of bytes in a buffer, with the ByteList header it reads written in the same buffer.

### Signature

```
lantern_keccak_at(header, bytes, length, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `header` | output | 24 bytes, at least 24 bytes before `bytes` in the same buffer |
| `bytes` | input | `length` bytes |
| `length` | input | u64 in a register |
| `out` | output | Bytes32 |

### Returns

- The status of `crypto_keccak256` of asm-crypto.

### Function does

- Writes at `header` a ByteList header of size, offset and count whose bytes are `bytes`, then calls `crypto_keccak256` with it.

### Function never

- Writes memory but `header`, `out` and its own stack.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 16 bytes on x86-64 (return address included), 16 bytes on ARM64, 16 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_keccak_at`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `header`, `bytes`, `length`, `out`.

## Function `lantern_sha256_at`

Constructs a ByteList header for aligned message bytes and writes their SHA-256 digest.

### Signature

```
lantern_sha256_at(bytes, length, header, digest) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `bytes` | input | Byte buffer with the extent specified below |
| `length` | input | Pointer to an 8-byte little-endian Uint64 count |
| `header` | output | 24-byte ByteList header in the same allocation as `bytes` |
| `digest` | output | 32 bytes in SHA-256 digest order |

### Caller must

- Align all four pointers to 8 bytes. Supply the complete fixed extents of `length`, `header` and `digest`.
- Place `bytes` at least 24 bytes after `header`. When the count is below 2^61 and the sum of the offset and count fits in a Uint64, supply an independently accessible allocation spanning `header` through the end of the message, including any gap.
- Keep the fixed header, digest and length extents pairwise disjoint. On success keep the digest disjoint from the complete constructed ByteList extent. The two readable arguments may overlap, including when the count is stored in the message bytes.
- Provide writable header and digest storage disjoint from code, constants and the callee stack. For a rejected count or total size the payload extent used by this call is zero.
- Supply the count as public metadata. Release the digest only where disclosing the message's SHA-256 is intended.

### Returns

- `LANTERN_OK` (0) when the header and digest are written.
- `LANTERN_INVALID_OVERFLOW` (4) if the count is at least 2^61 bytes or the header-to-payload offset plus the count does not fit in a Uint64. Both output buffers keep their entry values.

### Function does

- Loads the public count from `length`. On success, writes the total size, payload offset and payload count as three little-endian Uint64 fields at offsets 0, 8 and 16.
- Calls the linked [crypto_sha256](https://github.com/bitminetech/asm-crypto/blob/160e3959870a236ec4affc7b8c9d89bd58dbb77e/docs/reference/sha-256.md#function-crypto_sha256) on the constructed ByteList and the disjoint digest buffer.
- Uses public addresses and count for control and addressing. The message bytes may be secret, except for any bytes also read through `length`.

### Function never

- Reads the gap between the header and the payload, or the old contents of either output.
- Writes outside the header, digest and its stack.
- Makes an OS call or retains a caller pointer after return.

### Limits

- The wrapper's own frame uses 16 bytes on each ISA. The x86-64 figure includes its incoming return address. With the scalar SHA dependency the total bounds are 528 bytes on x86-64, 432 bytes on ARM64 and 496 bytes on RISC-V.
- On success the wrapper uses 21 instructions on x86-64, 18 on ARM64 and 21 on RISC-V, plus the SHA dependency's count-dependent work.
- The length and total-size overflow paths use 11 and 16 instructions on x86-64, 11 and 14 on ARM64, and 12 and 15 on RISC-V. On either path it returns before invoking SHA or accessing payload bytes.

### ABI

- Role: L0.
- Symbol: `lantern_sha256_at`, local to the Gloas fork object in the mainnet and minimal presets.
- Convention: the core ABI in ARCHITECTURE.md section 6. The unsigned 8-byte status is returned in the integer return register.
- Argument order: `bytes`, `length`, `header`, `digest`.
- Targets: Linux x86-64, ARM64 and RISC-V, Windows x86-64 and ARM64, and macOS x86-64 and ARM64. The x86-64 and ARM64 accelerated products bind the separately pinned SHA-extension implementation.

### Reference

- [SHA-256 hash32 at EthLib 1db5572e](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Cryptography/Hash/Sha256.lean).
- The [Lean ABI and status contract](../../lean/Reference/LanternReference/Sha256At.lean) uses that function for the digest and models the two header arithmetic checks.

### Proofs

- [Linked artifact check](../../tests/runner/check_sha256_at_linked.py) checks each loaded wrapper, its direct SHA call and the linked callee bytes. It also checks the two Gloas block hash call sites and their status branches.
- The artifact check emits Lean relocation certificates for the linked images on [x86-64](../../lean/Proofs/LanternProofs/X86_64/lantern_sha256_at/Linked.lean), [ARM64](../../lean/Proofs/LanternProofs/ARM64/lantern_sha256_at/Linked.lean) and [RISC-V](../../lean/Proofs/LanternProofs/RISCV64/lantern_sha256_at/Linked.lean).
- The [direct and mapped ABI vectors](../../tests/runner/sha256_at.py) cover padding boundaries, both overflow paths, allowed input aliasing and both block-hash call sites. The [generator](../../tests/generator/direct/sha256_at.py) also emits independent digest vectors for the pinned EthLib reference.
- The registered scalar `equal` proofs establish whole-function equivalence, ABI preservation and public memory and instruction traces on [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_sha256_at/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_sha256_at/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_sha256_at/Statement.lean).
- The RISC-V proof places the linked code and accessible buffers in the scalar Sail board's ordinary RAM. The relocation certificate checks the actual linked call displacement.
- The artifact and vector checks also cover accelerated bindings. The direct runners exercise the SHA and LX variants when the execution CPU advertises the required SHA features. Accelerated machine equivalence requires an execution proof for the pinned SHA-extension code.

## Type `RlpHeaderRequest`

### Layout

A fixed 16-byte buffer aligned to eight bytes holds the unsigned little-endian 64-bit payload length at offset 0 and the unsigned little-endian 64-bit base at offset 8.

### Rules

The base is 128 for a byte string or 192 for a list. The caller handles the single low byte exception before requesting a string prefix.

## Type `RlpHeaderOutput`

### Layout

A fixed 24-byte buffer aligned to eight bytes holds an unsigned little-endian 64-bit cursor at offset 0, seven padding bytes, and nine bytes of fixed storage at offsets 15 through 23.

### Rules

The encoding occupies the last one to nine bytes. Only these bytes and the cursor are observable. The cursor is the size for `lantern_rlp_head` and `lantern_rlp_uint` and the start offset for `lantern_rlp_prefix`. Callers must exclude padding and unused leading bytes when copying or hashing.

## Type `RlpUint256Output`

### Layout

A 48-byte buffer aligned to eight bytes stores the little-endian u64 encoded length at offset zero, seven padding bytes, and 33 bytes of storage at offsets 15 through 47.

### Rules

The length is between 1 and 33 inclusive. The block hash caller copies exactly that many bytes ending at byte 47. It excludes the length, padding and unused leading bytes.

## Type `NodeID`

A Uint256: 32 bytes, little endian.

### Rules

- Starts at a multiple of 8.

## Type `GossipTopic`

A gossip topic: its fork digest, its name and its subnet.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `fork_digest` | ForkDigest, in a u64 | The 4 bytes, then 4 zero bytes |
| 8 | `name` | u64 | `GOSSIP_*` of include/lantern.inc |
| 16 | `subnet_id` | u64 | The subnet of a subnet topic, else 0 |

### Rules

- `GOSSIP_BEACON_BLOCK` (1): the topic `beacon_block`.
- `GOSSIP_BEACON_AGGREGATE_AND_PROOF` (2): the topic `beacon_aggregate_and_proof`.
- `GOSSIP_BEACON_ATTESTATION` (3): the topic `beacon_attestation_{subnet_id}`, with a subnet.
- `GOSSIP_VOLUNTARY_EXIT` (4): the topic `voluntary_exit`.
- `GOSSIP_PROPOSER_SLASHING` (5): the topic `proposer_slashing`.
- `GOSSIP_ATTESTER_SLASHING` (6): the topic `attester_slashing`.
- `GOSSIP_SYNC_COMMITTEE_CONTRIBUTION_AND_PROOF` (7): the topic `sync_committee_contribution_and_proof`.
- `GOSSIP_SYNC_COMMITTEE` (8): the topic `sync_committee_{subnet_id}`, with a subnet.
- `GOSSIP_BLS_TO_EXECUTION_CHANGE` (9): the topic `bls_to_execution_change`.
- `GOSSIP_BLOB_SIDECAR` (10): the topic `blob_sidecar_{subnet_id}`, with a subnet.
- `GOSSIP_DATA_COLUMN_SIDECAR` (11): the topic `data_column_sidecar_{subnet_id}`, with a subnet.
- `GOSSIP_LIGHT_CLIENT_FINALITY_UPDATE` (12): the topic `light_client_finality_update`.
- `GOSSIP_LIGHT_CLIENT_OPTIMISTIC_UPDATE` (13): the topic `light_client_optimistic_update`.
- `GOSSIP_EXECUTION_PAYLOAD_BID` (14): the topic `execution_payload_bid` (gloas).
- `GOSSIP_EXECUTION_PAYLOAD` (15): the topic `execution_payload` (gloas).
- `GOSSIP_PAYLOAD_ATTESTATION_MESSAGE` (16): the topic `payload_attestation_message` (gloas).
- `GOSSIP_PROPOSER_PREFERENCES` (17): the topic `proposer_preferences` (gloas).
- `GossipTopic__mem` (24) bytes.

## Type `Seen`

The spec's `Seen` of every fork, and the blocks of `store.blocks` that have no post-state: a value with five parts of entries and an index.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the buffer |
| 8 | `keys` | PartRef | `SeenKey` entries: every set of the spec whose entries are numbers |
| 24 | `bits` | PartRef | `SeenBits` entries: `aggregate_data_roots` and `sync_contribution_data` |
| 40 | `blocks` | PartRef | `SeenBlock` entries |
| 56 | `headers` | PartRef | `SeenHeader` entries, back to back: `partial_data_column_headers` |
| 72 | `header_bytes` | u64 | Bytes of the `headers` part in use |
| 80 | `index` | PartRef | u32 slots: the hash index of `keys` |
| 96 | `roots` | PartRef | `SeenRoot` entries: the gloas sets keyed by roots and hashes |

### Rules

- `SEEN_FIXED` (112) bytes of fixed fields; the parts follow in the order `index`, `keys`, `bits`, `blocks`, `roots`, `headers`, and `headers` runs to the end of the buffer.
- The layout is the same in every fork; `roots` holds entries in gloas only.
- The `index` has as its count the slots: the smallest power of two at or above 2 * the capacity of `keys`; its bytes are 4 a slot, up to a whole number of words.
- A slot is 0 (empty) or the position of a key in `keys` + 1.
- The hash of a key (`kind`, `a`, `b`, `c`), all words mod 2^64, with M = `SEEN_HASH_M` (0xFFFFFFFF9E3779B1): h = `kind`, then h = h * M + `c`, h = h * M + `b`, h = h * M + `a`, then h = h xor (h >> 29).
- The `index` of a `Seen` is the one its keys give: every slot empty, then the position + 1 of each key, in key order, at the first empty slot of h, h + 1, ... mod the slots. So a key is in `keys` when a slot of that sequence before the first empty one names it.
- At most half the slots are full, so each sequence reaches an empty slot.
- The capacity of a part is the bytes up to the next part's offset over its entry size.
- `store.blocks` of the spec is the store's nodes and the `blocks` of seen: a root in seen names a block that is known, but failed its state transition or waits to be imported, so it has no post-state. A root in `store.block_states` is a node of the store.
- `block_payload_statuses` of the spec is `BlockNode.payload_status` for a node and `SeenBlock.payload_status` for a block of seen.
- Every byte of a part after its entries is zero: lantern_seen_init zeroes the parts, and the functions that remove entries zero what they leave. The `index` has no entries in this sense: its bytes are its slots.
- `Seen` holds the spec's sets for recent epochs and slots: lantern_seen_prune drops the entries the time checks of the validation rule out.

## Type `SeenRoom`

The capacities of the parts of a `Seen`.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `keys` | u64 | Capacity of `keys`: below `SEEN_KEYS_MAX` (2^31) |
| 8 | `bits` | u64 | Capacity of `bits` |
| 16 | `blocks` | u64 | Capacity of `blocks` |
| 24 | `header_bytes` | u64 | Bytes of `headers` |
| 32 | `roots` | u64 | Capacity of `roots` |

### Rules

- `SeenRoom__mem` (40) bytes.

## Type `SeenKey`

One entry of a set of `Seen` keyed by numbers.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `kind` | u64 | `SEEN_*` of include/lantern.inc: the spec's set |
| 8 | `a` | u64 | First number of the entry |
| 16 | `b` | u64 | Second, or 0 |
| 24 | `c` | u64 | Third, or 0 |

### Rules

- `SEEN_PROPOSER_SLOT` (1): the spec's `proposer_slots`, keyed by (slot, proposer index).
- `SEEN_AGGREGATOR_EPOCH` (2): the spec's `aggregator_epochs`, keyed by (epoch, aggregator index).
- `SEEN_VOLUNTARY_EXIT` (3): the spec's `voluntary_exit_indices`, keyed by (validator index).
- `SEEN_PROPOSER_SLASHING` (4): the spec's `proposer_slashing_indices`, keyed by (validator index).
- `SEEN_ATTESTER_SLASHING` (5): the spec's `attester_slashing_indices`, keyed by (validator index).
- `SEEN_ATTESTATION` (6): the spec's `attestation_validator_epochs`, keyed by (epoch, validator index).
- `SEEN_SYNC_CONTRIBUTION` (7): the spec's `sync_contribution_aggregator_slots`, keyed by (slot, aggregator index, subcommittee index).
- `SEEN_SYNC_MESSAGE` (8): the spec's `sync_message_validator_slots`, keyed by (slot, validator index, subnet ID).
- `SEEN_BLS_CHANGE` (9): the spec's `bls_to_execution_change_indices`, keyed by (validator index).
- `SEEN_DATA_COLUMN` (10): the spec's `data_column_sidecar_tuples`, keyed by (slot, proposer index, column index).
- `SEEN_BLOB_SIDECAR` (11): the spec's `blob_sidecar_tuples`, keyed by (slot, proposer index, blob index).
- `SEEN_PAYLOAD_ATTESTATION` (12): the spec's `payload_attestation_validators` (gloas), keyed by (slot, validator index).
- `SeenKey__mem` (32) bytes.

## Type `SeenBits`

The bits of an aggregate or a sync contribution that `Seen` keeps.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `kind` | u64 | `SEEN_AGGREGATE` (1) or `SEEN_CONTRIBUTION` (2) |
| 8 | `root` | Root | The aggregate's data root, or the contribution's beacon_block_root |
| 40 | `a` | u64 | The committee index, or the contribution's slot |
| 48 | `b` | u64 | The aggregate's target epoch, or the subcommittee index |
| 56 | `length` | u64 | Number of bits |
| 64 | `bits` | 256 bytes | The bits, in SSZ bit order |

### Rules

- `SeenBits__mem` (320) bytes: room for `MAX_VALIDATORS_PER_COMMITTEE` bits, the most a valid aggregate holds.

## Type `SeenBlock`

A block of `store.blocks` with no post-state.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `root` | Root | hash_tree_root of the block |
| 32 | `payload_status` | u64 | `PAYLOAD_STATUS_*` |
| 40 | `slot` | u64 | The block's slot: the gloas bid check reads `store.blocks[bid.parent_block_root].slot` |

### Rules

- `SeenBlock__mem` (48) bytes.

## Type `SeenHeader`

A partial data column header that `Seen` keeps.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `block_root` | Root | The key of `partial_data_column_headers` |
| 32 | `header_root` | Root | hash_tree_root of the header |
| 64 | `header` | `PartialDataColumnHeader` | The header's value; its size is the entry's size minus 64 |


## Type `SeenRoot`

One entry of a gloas set of `Seen` keyed by roots or hashes.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `kind` | u64 | `SEEN_ROOT_*` of include/lantern.inc: the spec's set |
| 8 | `slot` | u64 | The slot of the key, or 0 |
| 16 | `index` | u64 | The column index or builder index of the key, or 0 |
| 24 | `root` | Root | The root of the key, or zero bytes |
| 56 | `hash` | Hash32 | The hash of the key, or zero bytes |
| 88 | `keep` | u64 | The slot lantern_seen_prune reads |
| 96 | `value` | u64 | The value the set maps the key to, or 0 |
| 104 | `fee_recipient` | ExecutionAddress | The preferences' fee recipient, or zero bytes |
| 124 | `zero` | 4 bytes | Zero |

### Rules

- The key is the `SEEN_ROOT_KEY` (88) bytes from offset 0: two entries match when those bytes match.
- `SEEN_ROOT_COLUMN` (1): the spec's gloas `data_column_sidecar_tuples`, keyed by (`root` the block root, `index` the column index); `keep` is the sidecar's slot.
- `SEEN_ROOT_ENVELOPE` (2): the spec's `execution_payload_envelopes`, keyed by (`root` the block root, `index` the builder index); `keep` is the payload's `slot_number`.
- `SEEN_ROOT_PAYLOAD` (3): the spec's `execution_payloads`, keyed by `hash`, the payload's `block_hash`; `value` is the payload's `gas_limit`, the one field of the payload that a check reads; `keep` is the payload's `slot_number`.
- `SEEN_ROOT_BID_COUNT` (4): the spec's `execution_payload_bid_counts`, keyed by (`slot`, `hash` the parent block hash, `root` the parent block root, `index` the builder index); `value` is the count; `keep` is the slot.
- `SEEN_ROOT_BEST_BID` (5): the spec's `best_execution_payload_bid`, keyed by (`slot`, `hash` the parent block hash, `root` the parent block root); `value` is the bid value; `keep` is the slot.
- `SEEN_ROOT_PREFERENCES` (6): the spec's `proposer_preferences`, keyed by (`slot` the proposal slot, `root` the dependent root); `value` is the `target_gas_limit` and `fee_recipient` the `fee_recipient`, the fields of the preferences that a check reads; `keep` is the slot.
- `SeenRoot__mem` (128) bytes.

## Test vectors

### RLP headers

The [generator](../../tests/generator/rlp_header.py) covers each payload kind, lengths 0 through 255, every change of width through the 64-bit limit and a sweep of high bytes. The [reference runner](../../tests/runner/lean/RlpHeaderVectors.lean) compares 5,072 rows with pinned ETHLIB on both presets. The [ABI harness](../../tests/runner/rlp_header.c) checks each linked body at both guard pages and at an interior offset, including untouched bytes and saved registers.

- consensus-spec-tests v1.7.0-beta.5, `tests/<preset>/<fork>/networking/<handler>/` of phase0 to gloas, for mainnet and minimal.
  - File: `mainnet.tar.gz` and `minimal.tar.gz` of the release, with the SHA-256 in tests/generator/generate.py.
  - Handlers `get_custody_groups` and `compute_columns_for_custody_group` (fulu): the runner compares `result` with the output list.
  - Handlers `gossip_<topic>`: the runner follows `tests/formats/networking/gossip_validation.md` of the spec. It builds the store with lantern_get_forkchoice_store and lantern_on_block, records a `failed` or `pending` block with lantern_seen_add_block, sets a block's `payload_status` with lantern_store_payload_status, writes `finalized_checkpoint` into the store and, for fulu, `seen_partial_data_column_headers` into `seen`, then validates each message in order and compares `valid`, `ignore` or `reject`.
  - Gloas: the runner picks each message's type by the prefix of its file name (`execution_payload_bid_`, `execution_payload_envelope_`, `proposer_preferences_`, else the handler's type), as one case holds messages of several types. After lantern_on_block of a block with `late`, it clears the node's timeliness; with `payload`, it decodes the envelope and records it with lantern_on_execution_payload_envelope, as `NOT_VALIDATED` when the meta's status is `INVALIDATED`, then sets that status with lantern_store_payload_status. After the blocks it puts back the store's anchor time, clears `proposer_boost_root`, and writes `finalized_checkpoint` into each state it keeps as well as into the store: the format records the blocks with no on_tick and no boost.
  - Gloas states: the runner passes the post-state of the message's block as `block_state`; for a bid, the parent's post-state as `parent_state` and a copy after process_slots to the bid's slot as `bid_state`, with the parent's recorded envelope; for preferences, the dependent block's state, after process_slots to the lookahead start when it is behind it; `head` is get_head with its payload status.
  - Bellatrix: the runner passes as `justified_state` the state it keeps for the root of the store's `justified_checkpoint`.
  - Before each message the runner runs lantern_seen_prune with the store's `time_ms` at the earliest `current_time_ms` of the messages from it on, as the app prunes at each new slot: every result stays the case's.
  - Electra and fulu, after a valid `beacon_attestation`: the runner prunes a copy of seen at a time past the window of its target epoch, checks that the key is gone, and checks that the message with `data.index` 1 then gets [IGNORE] (the time checks first).
- Lantern's case of lantern_seen_prune, in every gossip file: a `Seen` with a key of each kind, a bits entry of each kind and a roots entry of each kind at each value around its bound, a store of two nodes and a `Seen` of one block; below the finalized slot, roots entries whose root or hash a node or the block names, and ones whose other field does. The entries kept, in their order, are those the rules keep, zero bytes follow them, the `index` names every kept key and no dropped one (the hash of the Rules of `Seen`, worked out by the runner), `blocks` and `headers` stay, and a second prune changes nothing.
  - The runner applies the `config` part of a gossip case over the preset's config.
- Lantern's cases of the p2p helpers, `<preset>-<fork>-p2p-<function>.bin` of phase0 to gloas, made by tests/generator/p2p.py: no official cases test these functions.
  - The expected results of the spec functions come from the spec modules of consensus-specs v1.7.0-beta.5 (36888ee), which the generator builds: each case runs the function with the case's `config` part over the preset's config. A null `output` is where the spec raises; the runner then expects the error the function documents.
  - lantern_compute_enr_fork_id and lantern_compute_next_fork_digest follow the text of the `eth2` field and Next fork digest sections, with compute_fork_digest and compute_fork_version of the spec module. lantern_gossip_topic, lantern_gossip_topic_parse and lantern_compute_message_id follow the text of Topics and messages of phase0 and of the message-id of phase0 and altair, with python-snappy 0.7.3.
  - The runner also checks each output buffer one entry or byte short, and the guard bytes after every output.
- consensus-spec-tests v1.7.0-beta.5, `tests/<preset>/<fork>/merkle_proof/single_merkle_proof/BeaconBlockBody/` of deneb to fulu.
  - Deneb and electra: the runner builds a `BlobSidecar` of the commitment that the case's `leaf_index` names, the case's `branch` and a block header with the body's root, and checks that lantern_verify_blob_sidecar_inclusion_proof accepts it, and rejects it with one branch byte changed.
  - Fulu: the runner builds a `PartialDataColumnHeader` of the body's `blob_kzg_commitments`, the case's `branch` and a block header with the body's root, and checks that lantern_verify_partial_data_column_header_inclusion_proof accepts it, and rejects it with one branch byte changed.

- The [Seen size generator](../../tests/generator/direct/seen_size.py) computes expected values from the documented layout using unbounded arithmetic. The vectors cover the power-of-two index transitions, the key limit, the exact u64 maximum, each product and sum overflow, and odd header sizes. The [native runner](../../tests/runner/check_seen_size_vectors.c) checks two initial output values, buffer guards, the ABI and the actual Seen initializer's sizing paths. The same rows exercise the pinned EthLib adapter.

- The [SHA-at generator](../../tests/generator/direct/sha256_at.py) uses Python SHA-256 for the direct vectors and EIP-7685 request hashing, and OpenSSL Keccak-256 for the Gloas block header. The [runner](../../tests/runner/check_sha256_at_vectors.c) tests zero length, SHA padding and block boundaries, distinct and overlapping readonly inputs, both output placements, unchanged bytes and overflow. Gloas caller cases exercise the empty list, multiple records across every packed alignment residue, exact request-list capacity and one-byte-short rejection.

## Results

<!-- CI generates the tick table for each function here. -->

### `lantern_get_custody_groups`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_compute_columns_for_custody_group`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_compute_subnet_for_data_column_sidecar`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_verify_data_column_sidecar_inclusion_proof`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_verify_partial_data_column_header_inclusion_proof`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_verify_partial_data_column_sidecar_kzg_proofs`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_compute_subnet_for_blob_sidecar`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_verify_blob_sidecar_inclusion_proof`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_compute_fork_version`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `lantern_compute_fork_digest`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_compute_attestation_subnet_prefix_bits`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_compute_min_epochs_for_block_requests`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_max_compressed_len`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_max_message_size`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_compute_subscribed_subnet`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_compute_subscribed_subnets`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_compute_max_request_blob_sidecars`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_compute_max_request_data_column_sidecars`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `lantern_compute_enr_fork_id`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_compute_next_fork_digest`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_gossip_topic`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_gossip_topic_parse`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_compute_message_id`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_seen_size`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_seen_init`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_seen_copy`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_seen_add_block`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_seen_restore`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_seen_prune`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_seen_floors`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_validate_beacon_block_gossip`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_validate_blinded_block_gossip`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_validate_beacon_aggregate_and_proof_gossip`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_validate_beacon_attestation_gossip`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_validate_voluntary_exit_gossip`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_validate_proposer_slashing_gossip`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_validate_attester_slashing_gossip`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_validate_sync_committee_contribution_and_proof_gossip`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_validate_sync_committee_message_gossip`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_validate_bls_to_execution_change_gossip`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_validate_blob_sidecar_gossip`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_validate_data_column_sidecar_gossip`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_validate_partial_data_column_sidecar_gossip`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_block_lookup`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_checkpoint_is`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_commitments_in_body`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_finalized_is_ancestor`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_finalized_slot`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_sidecar_time`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_header_checks`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_is_current_or_previous_epoch`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_is_future_epoch`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_is_future_slot`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_is_within_slot_range`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_seen_add_bits`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_seen_add_key`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_seen_bits_room`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_seen_find_block`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_seen_find_header`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_seen_find_key`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_seen_index`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_seen_key_room`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_seen_superset`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_verify_signed`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_sig_find`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_verify_signed_cached`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_verify_with_domain`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_compressed_len`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_next_fork_epoch`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |
