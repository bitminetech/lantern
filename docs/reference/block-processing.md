# Block processing

Every block step, for every fork.

## Contents

### Functions

- [`lantern_process_block`](#function-lantern_process_block): every block step, in spec order.
- [`lantern_process_block_header`](#function-lantern_process_block_header): checks the header and stores it.
- [`lantern_process_withdrawals`](#function-lantern_process_withdrawals): checks and applies the payload's withdrawals.
- [`lantern_get_expected_withdrawals`](#function-lantern_get_expected_withdrawals): the withdrawals the payload must hold.
- [`lantern_get_pending_partial_withdrawals`](#function-lantern_get_pending_partial_withdrawals): the withdrawals of the pending partial withdrawals.
- [`lantern_get_validators_sweep_withdrawals`](#function-lantern_get_validators_sweep_withdrawals): the withdrawals of the validator sweep.
- [`lantern_get_balance_after_withdrawals`](#function-lantern_get_balance_after_withdrawals): a balance less the withdrawals so far.
- [`lantern_apply_withdrawals`](#function-lantern_apply_withdrawals): lowers balances by withdrawals.
- [`lantern_update_next_withdrawal_index`](#function-lantern_update_next_withdrawal_index): moves the next withdrawal index.
- [`lantern_update_pending_partial_withdrawals`](#function-lantern_update_pending_partial_withdrawals): drops processed pending partial withdrawals.
- [`lantern_update_next_withdrawal_validator_index`](#function-lantern_update_next_withdrawal_validator_index): moves the sweep start.
- [`lantern_get_builder_withdrawals`](#function-lantern_get_builder_withdrawals): a withdrawal for each builder pending withdrawal, in order, up to MAX_WITHDRAWALS_PER_PAYLOAD - 1 with prior_withdrawals.
- [`lantern_get_builder_balance_after_withdrawals`](#function-lantern_get_builder_balance_after_withdrawals): a builder's balance less the amounts of withdrawals to it, at least 0.
- [`lantern_get_builders_sweep_withdrawals`](#function-lantern_get_builders_sweep_withdrawals): the withdrawals of up to MAX_BUILDERS_PER_WITHDRAWALS_SWEEP builders from next_withdrawal_builder_index.
- [`lantern_update_payload_expected_withdrawals`](#function-lantern_update_payload_expected_withdrawals): writes the withdrawals into state.payload_expected_withdrawals.
- [`lantern_update_builder_pending_withdrawals`](#function-lantern_update_builder_pending_withdrawals): drops the first processed_builder_withdrawals_count builder pending withdrawals.
- [`lantern_update_next_withdrawal_builder_index`](#function-lantern_update_next_withdrawal_builder_index): moves the builder sweep start by processed_builders_sweep_count, modulo the builder count, when there are builders.
- [`lantern_is_fully_withdrawable_validator`](#function-lantern_is_fully_withdrawable_validator): whether all of a balance may be withdrawn.
- [`lantern_is_partially_withdrawable_validator`](#function-lantern_is_partially_withdrawable_validator): whether the excess of a balance may be withdrawn.
- [`lantern_has_eth1_withdrawal_credential`](#function-lantern_has_eth1_withdrawal_credential): whether credentials have the 0x01 prefix.
- [`lantern_has_execution_withdrawal_credential`](#function-lantern_has_execution_withdrawal_credential): whether credentials have the 0x01 or 0x02 prefix.
- [`lantern_is_eligible_for_partial_withdrawals`](#function-lantern_is_eligible_for_partial_withdrawals): whether a pending partial withdrawal may be paid.
- [`lantern_get_pending_balance_to_withdraw`](#function-lantern_get_pending_balance_to_withdraw): the pending partial withdrawals of a validator.
- [`lantern_is_builder_index`](#function-lantern_is_builder_index): whether a validator index has BUILDER_INDEX_FLAG set.
- [`lantern_convert_builder_index_to_validator_index`](#function-lantern_convert_builder_index_to_validator_index): a builder index with BUILDER_INDEX_FLAG set.
- [`lantern_convert_validator_index_to_builder_index`](#function-lantern_convert_validator_index_to_builder_index): a validator index with BUILDER_INDEX_FLAG cleared.
- [`lantern_is_builder_withdrawal_credential`](#function-lantern_is_builder_withdrawal_credential): the first credential byte is BUILDER_WITHDRAWAL_PREFIX.
- [`lantern_is_active_builder`](#function-lantern_is_active_builder): a builder whose deposit epoch is finalized and who has not started an exit.
- [`lantern_get_pending_balance_to_withdraw_for_builder`](#function-lantern_get_pending_balance_to_withdraw_for_builder): the amounts of a builder's pending withdrawals and pending payments.
- [`lantern_can_builder_cover_bid`](#function-lantern_can_builder_cover_bid): whether a builder's balance, less MIN_DEPOSIT_AMOUNT and its pending withdrawals, covers a bid.
- [`lantern_initiate_builder_exit`](#function-lantern_initiate_builder_exit): sets a builder's withdrawable epoch to the current epoch plus MIN_BUILDER_WITHDRAWABILITY_DELAY.
- [`lantern_settle_builder_payment`](#function-lantern_settle_builder_payment): moves the withdrawal of a pending payment, when its amount is not 0, to the builder pending withdrawals, and empties the payment.
- [`lantern_process_execution_payload`](#function-lantern_process_execution_payload): checks the payload and stores its header.
- [`lantern_is_merge_transition_complete`](#function-lantern_is_merge_transition_complete): whether the state holds a payload header.
- [`lantern_is_merge_transition_block`](#function-lantern_is_merge_transition_block): whether a body holds the first payload.
- [`lantern_is_execution_enabled`](#function-lantern_is_execution_enabled): whether a block runs its payload.
- [`lantern_get_blob_parameters`](#function-lantern_get_blob_parameters): the blob limit of an epoch.
- [`lantern_kzg_commitment_to_versioned_hash`](#function-lantern_kzg_commitment_to_versioned_hash): the versioned hash of a commitment.
- [`lantern_compute_time_at_slot`](#function-lantern_compute_time_at_slot): the start time of a slot.
- [`lantern_verify_execution_payload_bid_signature`](#function-lantern_verify_execution_payload_bid_signature): bls.Verify of the builder's key, the signing root of the bid in the DOMAIN_BEACON_BUILDER domain, and the bid's signature.
- [`lantern_verify_execution_payload_envelope_signature`](#function-lantern_verify_execution_payload_envelope_signature): bls.Verify of the signer's key, the signing root of the envelope in the DOMAIN_BEACON_BUILDER domain, and the envelope's signature.
- [`lantern_process_execution_payload_bid`](#function-lantern_process_execution_payload_bid): checks the block's execution payload bid, records its pending payment, and stores it as state.latest_execution_payload_bid.
- [`lantern_process_parent_execution_payload`](#function-lantern_process_parent_execution_payload): when the bid builds on the parent's payload, checks the parent's execution requests against the parent bid and applies them; else checks that there are none.
- [`lantern_apply_parent_execution_payload`](#function-lantern_apply_parent_execution_payload): settles the parent's builder payment, applies the parent's execution requests, marks the parent's payload available and takes its block hash.
- [`lantern_process_randao`](#function-lantern_process_randao): checks the RANDAO reveal and mixes it in.
- [`lantern_process_eth1_data`](#function-lantern_process_eth1_data): counts the eth1 vote.
- [`lantern_process_operations`](#function-lantern_process_operations): applies each operation of the body.
- [`lantern_process_deposit`](#function-lantern_process_deposit): checks a deposit's proof and applies it.
- [`lantern_apply_deposit`](#function-lantern_apply_deposit): credits a deposit, or adds a validator for it.
- [`lantern_process_proposer_slashing`](#function-lantern_process_proposer_slashing): slashes a proposer of two headers.
- [`lantern_process_attester_slashing`](#function-lantern_process_attester_slashing): slashes the attesters of two conflicting attestations.
- [`lantern_process_attestation`](#function-lantern_process_attestation): records an attestation's participation flags.
- [`lantern_process_voluntary_exit`](#function-lantern_process_voluntary_exit): starts a signed exit.
- [`lantern_process_bls_to_execution_change`](#function-lantern_process_bls_to_execution_change): moves BLS credentials to an execution address.
- [`lantern_process_deposit_request`](#function-lantern_process_deposit_request): queues a deposit request.
- [`lantern_process_withdrawal_request`](#function-lantern_process_withdrawal_request): exits or queues a partial withdrawal.
- [`lantern_process_consolidation_request`](#function-lantern_process_consolidation_request): switches to compounding or queues a consolidation.
- [`lantern_is_valid_switch_to_compounding_request`](#function-lantern_is_valid_switch_to_compounding_request): whether a consolidation request switches a validator to compounding.
- [`lantern_switch_to_compounding_validator`](#function-lantern_switch_to_compounding_validator): sets the 0x02 prefix and queues the excess balance.
- [`lantern_queue_excess_active_balance`](#function-lantern_queue_excess_active_balance): moves the balance above MIN_ACTIVATION_BALANCE to a pending deposit.
- [`lantern_compute_consolidation_epoch_and_update_churn`](#function-lantern_compute_consolidation_epoch_and_update_churn): the consolidation epoch, and the churn update.
- [`lantern_is_valid_builder_deposit_signature`](#function-lantern_is_valid_builder_deposit_signature): bls.Verify(pubkey, signing root of the DepositMessage in the builder deposit domain, signature).
- [`lantern_is_pending_validator`](#function-lantern_is_pending_validator): whether a pending deposit for a pubkey has a valid signature.
- [`lantern_get_index_for_new_builder`](#function-lantern_get_index_for_new_builder): the first builder that has exited and has a balance of 0, else the builder count.
- [`lantern_add_builder_to_registry`](#function-lantern_add_builder_to_registry): sets or appends a new Builder at lantern_get_index_for_new_builder.
- [`lantern_process_builder_deposit_request`](#function-lantern_process_builder_deposit_request): adds a builder for a new key with a valid signature, or credits a known builder.
- [`lantern_process_builder_exit_request`](#function-lantern_process_builder_exit_request): starts the exit of an active builder whose execution address sent the request and who has no pending withdrawals.
- [`lantern_process_sync_aggregate`](#function-lantern_process_sync_aggregate): checks the sync aggregate and pays its participants.
- [`lantern_is_attestation_same_slot`](#function-lantern_is_attestation_same_slot): whether an attestation votes for the block proposed at its slot: slot 0, or the slot's block root differs from the slot before's.
- [`lantern_compute_ptc`](#function-lantern_compute_ptc): the payload timeliness committee of a slot: PTC_SIZE members drawn by balance from the slot's committees.
- [`lantern_get_ptc`](#function-lantern_get_ptc): the payload timeliness committee of a slot from state.ptc_window.
- [`lantern_get_indexed_payload_attestation`](#function-lantern_get_indexed_payload_attestation): a payload attestation with the sorted committee members whose bits are set.
- [`lantern_is_valid_indexed_payload_attestation`](#function-lantern_is_valid_indexed_payload_attestation): non empty and sorted indices, and a valid aggregate signature of their keys.
- [`lantern_process_payload_attestation`](#function-lantern_process_payload_attestation): checks a payload attestation for the parent block at the slot before, and its signature.
- [`lantern_slash_validator`](#function-lantern_slash_validator): slashes a validator and pays the whistleblower.
- [`lantern_is_slashable_attestation_data`](#function-lantern_is_slashable_attestation_data): whether two attestation datas conflict.
- [`lantern_is_valid_indexed_attestation`](#function-lantern_is_valid_indexed_attestation): checks the indices and signature of an indexed attestation.
- [`lantern_get_committee_indices`](#function-lantern_get_committee_indices): the set committee bits.
- [`lantern_get_committee_count_per_slot`](#function-lantern_get_committee_count_per_slot): the committees of each slot of an epoch.
- [`lantern_compute_committee`](#function-lantern_compute_committee): one committee of a shuffle.
- [`lantern_get_beacon_committee`](#function-lantern_get_beacon_committee): a committee of a slot.
- [`lantern_get_attesting_indices`](#function-lantern_get_attesting_indices): the attesters of an attestation.
- [`lantern_get_indexed_attestation`](#function-lantern_get_indexed_attestation): an attestation with its attesters.
- [`lantern_get_attestation_participation_flag_indices`](#function-lantern_get_attestation_participation_flag_indices): the flags an attestation earns.
- [`lantern_attestation_flags`](#function-lantern_attestation_flags): gloas get_attestation_participation_flag_indices with the parent's payload made available first.
- [`lantern_get_beacon_proposer_index`](#function-lantern_get_beacon_proposer_index): the proposer of the state's slot.
- [`lantern_get_set_bit_count`](#function-lantern_get_set_bit_count): the set bits of a bit vector.
- [`lantern_xor`](#function-lantern_xor): the xor of two Bytes32.
- [`lantern_committee_cache_size`](#function-lantern_committee_cache_size): the bytes of a committee cache for a number of validators.
- [`lantern_committee_cache_init`](#function-lantern_committee_cache_init): lays out an empty committee cache.
- [`lantern_pubkey_cache_size`](#function-lantern_pubkey_cache_size): the bytes of a public key cache for a number of validators.
- [`lantern_pubkey_cache_init`](#function-lantern_pubkey_cache_init): lays out an empty public key cache.
- [`lantern_attestation_memo`](#function-lantern_attestation_memo): process_attestation, with one get_base_reward_per_increment shared by the attestations of a block.
- [`lantern_block_sigs`](#function-lantern_block_sigs): the signature checks of a block's attestations at once on the pool, into the SigTable.
- [`lantern_block_sig_keys`](#function-lantern_block_sig_keys): the PubkeyCache entries of some indices, filled.
- [`lantern_block_sig_entry`](#function-lantern_block_sig_entry): the SigEntry of an indexed attestation's check.
- [`lantern_block_sig_job`](#function-lantern_block_sig_job): a job of lantern_block_sigs.
- [`lantern_sig_find_indexed`](#function-lantern_sig_find_indexed): the SigTable's answer for a check of the keys of some validator indices.
- [`lantern_indexed_attestation_valid`](#function-lantern_indexed_attestation_valid): is_valid_indexed_attestation, with the sum of the keys from the key sums of a committee cache when it can.
- [`lantern_attestation_key_sum`](#function-lantern_attestation_key_sum): the sum of the public keys of an attestation's attesting validators, from the key sums of a committee cache.
- [`lantern_key_sum_make`](#function-lantern_key_sum_make): makes the KeySum of a committee.
- [`lantern_key_sum_scan`](#function-lantern_key_sum_scan): checks the cache status of a committee member against its full public key.
- [`lantern_committee_find`](#function-lantern_committee_find): the entry of a CommitteeCache for an epoch and a key.
- [`lantern_committee_key`](#function-lantern_committee_key): the key of an epoch's shuffling in a CommitteeCache.
- [`lantern_find_pubkey`](#function-lantern_find_pubkey): the index of the validator with a public key.
- [`lantern_sync_indices`](#function-lantern_sync_indices): lantern_find_pubkeys, with the SyncIndices of a PubkeyCache.
- [`lantern_find_pubkeys`](#function-lantern_find_pubkeys): all_pubkeys.index(pubkey) for each key of a sync committee.
- [`lantern_builder_find`](#function-lantern_builder_find): the index of the builder with a public key, or the builder count.
- [`lantern_ptc_at`](#function-lantern_ptc_at): the position of a slot in the payload timeliness committee window.
- [`lantern_append_pending_deposit`](#function-lantern_append_pending_deposit): appends a PendingDeposit to a state.
- [`lantern_append_withdrawal`](#function-lantern_append_withdrawal): appends a Withdrawal to a Withdrawals value.
- [`lantern_append_address_withdrawal`](#function-lantern_append_address_withdrawal): appends a Withdrawal with a given 20-byte address to a Withdrawals value.
- [`lantern_concat_withdrawals`](#function-lantern_concat_withdrawals): the list all = prior + new, for get_balance_after_withdrawals.
- [`lantern_all_zero`](#function-lantern_all_zero): whether bytes are all zero.
- [`lantern_build_payload_header`](#function-lantern_build_payload_header): the ExecutionPayloadHeader of an execution payload, for lantern_process_execution_payload.
- [`lantern_check_header_signature`](#function-lantern_check_header_signature): checks the signature of a signed block header of a proposer slashing.
- [`lantern_randao_step`](#function-lantern_randao_step): process_randao, with or without the check of the reveal's signature.
- [`lantern_sort_u64`](#function-lantern_sort_u64): sorts u64 entries ascending.
- [`lantern_validator_room`](#function-lantern_validator_room): the fewest free entries in the validator lists of a state.
- [`lantern_verify_root_signature`](#function-lantern_verify_root_signature): verifies a BLS signature over a signing root.

### Types

- [`PubkeyCache`](#type-pubkeycache): the decoded public keys of the validators.
- [`SigTable`](#type-sigtable): checked signatures with their whole inputs, in a PubkeyCache.
- [`SigEntry`](#type-sigentry): one checked signature.
- [`CommitteeCache`](#type-committeecache): the shuffled active validators of a few epochs.
- [`CommitteeEntry`](#type-committeeentry): one epoch's shuffling in a `CommitteeCache`.
- [`KeySum`](#type-keysum): the sum of one committee's public keys in a `CommitteeCache`.
- [`ExpectedWithdrawals`](#type-expectedwithdrawals): the withdrawals of a payload, with what they used up.
- [`WithdrawalsSweep`](#type-withdrawalssweep): withdrawals of one source, with the next index and the entries used.
- [`BlobParameters`](#type-blobparameters): an epoch and its blob limit.

## Spec

- Document: [consensus-specs v1.7.0-beta.5](https://github.com/ethereum/consensus-specs/tree/36888ee87b0faa6ad7804b017a0184e8e6e6a1c6/specs), each function at its definition in the fork of its object (include/forks.inc).
- Section: Block processing of `beacon-chain.md` in phase0, altair, bellatrix, capella, deneb, electra and fulu, with the helpers it calls.

## Function `lantern_process_block`

process_block_header, process_withdrawals, process_execution_payload, process_randao, process_eth1_data, process_operations and process_sync_aggregate (gloas: process_parent_execution_payload first, and process_execution_payload_bid for process_execution_payload); stops at the first failed check.

### Signature

```
lantern_process_block(state, block, execution_valid, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `block` | input | `BeaconBlock` |
| `execution_valid` | input | u64: the bits under Caller must |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID` or the first failed check.
- `LANTERN_BUFFER_TOO_SMALL`: scratch, or room for the body's appends, is short. Checked before any step runs.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.
- `execution_valid`: bit 0 is the execution engine's answer to the payload, 1 valid and 0 not; gloas blocks hold no payload and do not read it. Bit 1 is for block production only (beacon-api.md, produceBlockV3 with `skip_randao_verification`): no check of the RANDAO reveal's signature, and the reveal is mixed in as process_randao does.

### Function does

- Phase0: the header, RANDAO, eth1 data and operations.
- Altair and later: also the sync aggregate last.
- Bellatrix: also the execution payload after the header, when lantern_is_execution_enabled.
- Capella to fulu: also the withdrawals and the execution payload after the header.
- Gloas: lantern_process_parent_execution_payload, the header, lantern_process_withdrawals of the state alone, lantern_process_execution_payload_bid, RANDAO, eth1 data, the operations with parent_slot (the slot of state.latest_block_header before the header step), and the sync aggregate.
- Checks the scratch and the room of `state` before any change to `state` (lantern_block_room, lantern_block_scratch).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 160 bytes on ARM64, 160 bytes on RISC-V.
- Scratch: S(10), or the more bytes lantern_block_scratch names.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_block` in the object of every fork, with `_` before it on macOS; `lantern_process_block` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `block`, `execution_valid`, `config`, `scratch`, `result`.

## Function `lantern_process_block_header`

Checks slot, proposer, parent root and that the proposer is not slashed; stores the header with a zero state root.

### Signature

```
lantern_process_block_header(state, block, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `block` | input | `BeaconBlock` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, or the first failed check: `LANTERN_INVALID_BLOCK_SLOT`, `LANTERN_INVALID_BLOCK_OLDER`, `LANTERN_INVALID_PROPOSER_INDEX`, `LANTERN_INVALID_VALIDATOR_INDEX`, `LANTERN_INVALID_PARENT_ROOT` or `LANTERN_INVALID_PROPOSER_SLASHED`.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Checks the scratch and the room of `state` before any change to `state`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 176 bytes on x86-64 (return address included), 176 bytes on ARM64, 176 bytes on RISC-V.
- Scratch: S(0).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_block_header` in the object of every fork, with `_` before it on macOS; `lantern_process_block_header` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `block`, `config`, `scratch`, `result`.

## Function `lantern_process_withdrawals`

Checks that the payload's withdrawals are the expected ones, then applies them and moves the withdrawal indices.

### Signature

```
lantern_process_withdrawals(state, payload, config, scratch, result) -> status      (capella to fulu)
lantern_process_withdrawals(state, config, scratch, result) -> status               (gloas)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `payload` | input | `ExecutionPayload`, capella to fulu only |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, or `LANTERN_INVALID_WITHDRAWALS` when the payload's withdrawals are not the expected ones. A failed index check in `lantern_apply_withdrawals` sets the result to `LANTERN_INVALID_VALIDATOR_INDEX` and skips subsequent updates. Gloas: `LANTERN_VALID`, or the failed check of a callee.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short. Gloas: also when state.payload_expected_withdrawals has no room for the withdrawals; the state is unchanged.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Electra and later: also drops the processed pending partial withdrawals.
- Gloas: returns with no change when state.latest_block_hash is not the block hash of state.latest_execution_payload_bid (the parent block is empty). Else the expected withdrawals, lantern_update_payload_expected_withdrawals, lantern_apply_withdrawals, then the next withdrawal index, the builder pending withdrawals, the pending partial withdrawals, the next builder index and the next validator index.
- Gloas: lantern_update_payload_expected_withdrawals runs before lantern_apply_withdrawals, which the spec runs first. It reads only the expected withdrawals, so the state is the same, and its room check comes before any change.
- Checks the scratch and the room of `state` before any change to `state`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.
- Scratch: S(0).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_withdrawals` in the object of capella to gloas, with `_` before it on macOS; `lantern_process_withdrawals` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `payload`, `config`, `scratch`, `result` in capella to fulu; `state`, `config`, `scratch`, `result` in gloas.

## Function `lantern_get_expected_withdrawals`

The pending partial withdrawals, then the sweep withdrawals, from state.next_withdrawal_index; gloas adds the builder withdrawals.

### Signature

```
lantern_get_expected_withdrawals(state, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `scratch` | scratch | `Scratch` |
| `out` | output | `ExpectedWithdrawals` |

### Returns

- `LANTERN_OK`: `out` holds the withdrawals.
- `LANTERN_BUFFER_TOO_SMALL`: scratch has fewer than 8 + 2 * the bytes of a `WithdrawalsSweep` + the bytes of a `Withdrawals` value.
- A `LANTERN_INVALID_*` code: a check of a callee failed.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Appends each sweep’s entries directly to the accumulated output, leaving the earlier entries in place.

- Capella and deneb: the validator sweep, with processed_partial_withdrawals_count 0.
- Electra and fulu: the pending partial withdrawals, then the validator sweep.
- Gloas: lantern_get_builder_withdrawals, the pending partial withdrawals, lantern_get_builders_sweep_withdrawals, then the validator sweep; `out` also holds processed_builder_withdrawals_count and processed_builders_sweep_count.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_expected_withdrawals` in the object of capella to gloas, with `_` before it on macOS; `lantern_get_expected_withdrawals` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `scratch`, `out`.

## Function `lantern_get_pending_partial_withdrawals`

The withdrawable pending partial withdrawals, up to the limit after prior_withdrawals.

### Signature

```
lantern_get_pending_partial_withdrawals(state, withdrawal_index, prior_withdrawals, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `withdrawal_index` | input | u64 |
| `prior_withdrawals` | input | `Withdrawals` value |
| `scratch` | scratch | `Scratch`: 8 + the bytes of a `Withdrawals` value, capacity checked on entry |
| `out` | output | `WithdrawalsSweep` |

### Returns

- `LANTERN_INVALID_OVERFLOW` if the next withdrawal index or a withdrawal sum would overflow, or if earlier withdrawals exceed the balance.
- `LANTERN_OK`: `out` holds the result.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short.
- `LANTERN_INVALID_VALIDATOR_INDEX`: a pending withdrawal names no validator.
- `LANTERN_INVALID_WITHDRAWALS_LIMIT`: prior_withdrawals is above the limit.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.
- Supply eight-byte-aligned arguments and a disjoint output of 808 bytes on mainnet or 232 on minimal.

### Function does

- Check scratch capacity first (800 bytes on mainnet, 224 on minimal). Reject a prior count above the payload limit minus one. Leave scratch unchanged and scan prior and newly emitted withdrawals in place.
- Process the queue in order. Stop at the first future entry, at the sweep limit of eight new withdrawals on mainnet or two on minimal, or when only one payload slot remains.
- Deduct earlier withdrawals for each validator. Pay at most the requested amount from the balance above 32 ETH when the validator has no scheduled exit and an effective balance of at least 32 ETH.
- Return the next withdrawal index, the count of processed entries including skipped validators, and the emitted list with zero padding after each address. Discard partial output on index or arithmetic errors.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), zero on ARM64 and RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_pending_partial_withdrawals` in the object of electra to gloas, with `_` before it on macOS; `lantern_get_pending_partial_withdrawals` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `withdrawal_index`, `prior_withdrawals`, `scratch`, `out`.

## Function `lantern_get_validators_sweep_withdrawals`

The full and partial withdrawals of up to MAX_VALIDATORS_PER_WITHDRAWALS_SWEEP validators from next_withdrawal_validator_index.

### Signature

```
lantern_get_validators_sweep_withdrawals(state, withdrawal_index, prior_withdrawals, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `withdrawal_index` | input | u64 |
| `prior_withdrawals` | input | `Withdrawals` value |
| `scratch` | scratch | `Scratch`: 8 + the bytes of a `Withdrawals` value, capacity checked on entry |
| `out` | output | `WithdrawalsSweep` |

### Returns

- `LANTERN_INVALID_OVERFLOW` if the next withdrawal index or a withdrawal sum would overflow, or if earlier withdrawals exceed the balance.
- `LANTERN_OK`: `out` holds the result.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short.
- `LANTERN_INVALID_VALIDATOR_INDEX`: next_withdrawal_validator_index names no validator.
- `LANTERN_INVALID_WITHDRAWALS_LIMIT`: prior_withdrawals is at MAX_WITHDRAWALS_PER_PAYLOAD or above.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.
- Supply eight-byte-aligned arguments and a disjoint output of 808 bytes on mainnet or 232 on minimal.

### Function does

- Check scratch capacity first (800 bytes on mainnet, 224 on minimal). Reject a full prior list before writing. Read prior and new withdrawals directly, leaving scratch unchanged.
- Visit validators in circular order until reaching the sweep bound, validator count or payload withdrawal limit. Deduct earlier withdrawals with checked arithmetic before evaluating credentials.
- Accept prefix 1 in every supported fork and prefix 2 from Electra. Withdraw the full remaining positive balance when the validator is due. Otherwise check the effective balance and withdraw only the excess above its maximum.
- The maximum is 32 ETH through Deneb. From Electra it rises to 2,048 ETH for compounding credentials. A partial withdrawal requires the effective balance to equal this maximum.
- Return the next withdrawal index, number of validators visited and emitted list. Zero the four padding bytes following each address. Discard partial output on index or arithmetic errors.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), zero on ARM64 and RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_validators_sweep_withdrawals` in the object of capella to gloas, with `_` before it on macOS; `lantern_get_validators_sweep_withdrawals` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `withdrawal_index`, `prior_withdrawals`, `scratch`, `out`.

## Function `lantern_get_balance_after_withdrawals`

state.balances[validator_index] less the amounts of withdrawals to it.

### Signature

```
lantern_get_balance_after_withdrawals(state, validator_index, withdrawals, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `validator_index` | input | u64 |
| `withdrawals` | input | `Withdrawals` value |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`: `out` holds the balance.
- `LANTERN_INVALID_OVERFLOW`: the withdrawn sum is above the balance.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range, `state % 8 == 0`, `Fits state (beaconStateMinBytes preset)`, `balances` `PartRef` at `balancesOffset preset` (`0x80138` mainnet, `0x1138` minimal) has 8-byte aligned offset `>= beaconStateMinBytes preset`, and `Fits (state + balances.offset) (8 * balances.count)`.
- Pass a supported fork (`capella..gloas`), a valid readable 8-byte `u64` pointer (`validator_index`) with `validator_index % 8 == 0`, `Fits validator_index 8`, and `*validator_index < balances.count`, a valid readable `Withdrawals` list pointer (`withdrawals`) with `withdrawals % 8 == 0` and `Fits withdrawals (24 + withdrawals.count * 48)`, and a valid writable 8-byte `u64` output pointer (`out`) with `out % 8 == 0`, `Fits out 8`, and `out` byte-disjoint from `state`, `state.balances`, `validator_index`, and `withdrawals`.
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Reads `*validator_index` (`+0`) and `withdrawals.count` (`+16`), iterates over each 48-byte `Withdrawal` entry starting at `withdrawals + 24`, adding `withdrawal.amount` (`+40`) whenever `withdrawal.validator_index` (`+8`) equals `*validator_index` and returning `LANTERN_INVALID_OVERFLOW` (`4`) without writing `out` if the running sum overflows `u64`.
- Reads the `state.balances` `PartRef` (`+0x80138` mainnet / `+0x1138` minimal) and `balances[*validator_index]`, returns `LANTERN_INVALID_OVERFLOW` (`4`) without writing `out` if the withdrawn sum exceeds the balance, and otherwise writes `balance - sum` as an 8-byte little-endian `u64` to `out` and returns `LANTERN_OK` (`0`), matching `EthLib.Consensus.getBalanceAfterWithdrawals` across `mainnet`/`minimal` presets and `capella..gloas` forks.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_balance_after_withdrawals` in the object of capella to gloas, with `_` before it on macOS; `lantern_get_balance_after_withdrawals` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `validator_index`, `withdrawals`, `out`.

### Reference

- `lean/Reference/LanternReference/GetBalanceAfterWithdrawals.lean`: `Lantern.Reference.GetBalanceAfterWithdrawals.spec` backed by `ImportedEthLib` (`EthLib.Consensus.getBalanceAfterWithdrawals`), with `Lantern.Reference.GetBalanceAfterWithdrawals.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_get_balance_after_withdrawals.Equal`): `Lantern.X86_64.lantern_get_balance_after_withdrawals.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 14 + 9 * withdrawalsCount m a`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_get_balance_after_withdrawals.Equal`): `Lantern.ARM64.lantern_get_balance_after_withdrawals.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = (mainnet => 18 | minimal => 14) + 10 * withdrawalsCount m a`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_get_balance_after_withdrawals.Equal`): `Lantern.RISCV64.lantern_get_balance_after_withdrawals.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 22 + 10 * withdrawalsCount m a`, `stackBound = 0`).

## Function `lantern_apply_withdrawals`

decrease_balance by each withdrawal; gloas lowers a builder's balance for a builder withdrawal.

### Signature

```
lantern_apply_withdrawals(state, withdrawals) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `withdrawals` | input | `Withdrawals` value |

### Returns

- `LANTERN_OK` after applying the entire list, including an empty list.
- `LANTERN_INVALID_VALIDATOR_INDEX` if any validator or builder index is out of range. The state is unchanged, even if earlier indices are valid.

### Caller must

- Pass a valid, eight-byte aligned `BeaconState` with in-range PartRefs and a separate, eight-byte aligned packed `Withdrawals` list for the same preset and fork.
- Place the 48-byte records directly after the 24-byte list header. The count must fit the allocation and the preset limit (4 on minimal, 16 on mainnet). On Gloas the builder array follows the balances.

### Function does

Checks every index before the first write. On Gloas, bit 40 selects a builder and is cleared to obtain the builder index. Other withdrawals use the whole validator index. Each amount is subtracted in list order with a floor of zero. Repeated targets use the balance left by earlier withdrawals.

### Effects

The inputs are public. Only the selected balances can change. This function has no callees.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_apply_withdrawals` in the object of capella to gloas, with `_` before it on macOS; `lantern_apply_withdrawals` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `withdrawals`.

### Reference

The [contract](../../lean/Reference/LanternReference/ApplyWithdrawals.lean) and [shared proof](../../lean/Proofs/LanternProofs/ApplyWithdrawals.lean) relate the two balance arrays to pinned [ETHLIB applyWithdrawals](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Transition/Withdrawals.lean). They cover successful updates and errors anywhere in the list.

### Proofs

- The expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_apply_withdrawals/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_apply_withdrawals/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_apply_withdrawals/Statement.lean) cover both presets from Capella through Gloas.
- The [linked checker](../../tests/runner/check_apply_withdrawals_linked.py) checks each body and the call from `lantern_process_withdrawals`, including argument setup, target and status handling.
- The [generator](../../tests/generator/apply_withdrawals.py) supplies 2,120 cases to the [ETHLIB runner](../../tests/runner/apply_withdrawals_reference.sh) and [binary harness](../../tests/runner/apply_withdrawals.c).

### Performance

On Linux x86-64 mainnet Gloas, ten alternating pairs after warmup on AMD EPYC 4345P core 12 gave the following nanoseconds per call using `CLOCK_MONOTONIC_RAW`. Each withdrawal debits one unit from a distinct account. The mixed list alternates validators and builders. The benchmark checks final balances and status.

| Withdrawals | Calls per sample | Previous median (range) | Leaf median (range) |
|---|---|---|---|
| Empty | 1,000,000 | 0.839 (0.827–1.485) | 0.781 (0.772–1.172) |
| 4 validators | 200,000 | 5.633 (5.613–5.651) | 2.725 (2.704–6.074) |
| 16 validators | 200,000 | 19.697 (19.623–19.767) | 8.814 (8.567–9.713) |
| 16 mixed | 200,000 | 14.997 (14.978–15.044) | 12.362 (11.619–13.476) |

## Function `lantern_update_next_withdrawal_index`

The last withdrawal's index plus 1, when there is one.

### Signature

```
lantern_update_next_withdrawal_index(state, withdrawals) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `withdrawals` | input | `Withdrawals` value |

### Returns

- `LANTERN_OK`, always.

### Caller must

- Supported fork: `capella` through `gloas`.
- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range, 8-byte aligned (`state % 8 == 0`), fitting in 64-bit address space through `next_withdrawal_index + 8` (`Fits state (beaconStateMinBytes preset fork)`).
- `withdrawals` is a valid `Withdrawals` value (`capella..gloas`, stride 48 bytes), 8-byte aligned (`withdrawals % 8 == 0`), with `count <= MAX_WITHDRAWALS_PER_PAYLOAD` (`16` mainnet, `4` minimal), fitting in 64-bit address space (`Fits withdrawals (24 + count * 48)`), and byte-disjoint from `state` (`Apart state (beaconStateMinBytes preset fork) withdrawals (24 + count * 48)`).
- If `0 < count`, the last withdrawal's `index` (`u64At m (withdrawals + 24 + (count - 1) * 48)`) is `< 2^64 - 1` so `EthLib.Consensus.updateNextWithdrawalIndex` does not overflow.
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with stack/return alignment and disjoint code, stack, and writable `state` regions.

### Function does

- Reads `withdrawals.count` at `withdrawals + 16`.
- When `count == 0`, leaves `state` unchanged and returns `LANTERN_OK` (`0`).
- When `0 < count`, reads the last withdrawal's `index` at `withdrawals + 24 + (count - 1) * 48`, writes `last.index + 1` as an 8-byte little-endian `u64` to `state.next_withdrawal_index` (`state + 0x29c268` mainnet / `0x2868` minimal for `capella..fulu`, `state + 0x29c278` mainnet / `0x2878` minimal for `gloas`, matching `EthLib.Consensus.updateNextWithdrawalIndex`), preserves all other bytes in `state`, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_update_next_withdrawal_index` in the object of capella to gloas, with `_` before it on macOS; `lantern_update_next_withdrawal_index` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `withdrawals`.

### Reference

- `lean/Reference/LanternReference/UpdateNextWithdrawalIndex.lean`: `Lantern.Reference.UpdateNextWithdrawalIndex.spec` backed by `ImportedEthLib` (`EthLib.Consensus.updateNextWithdrawalIndex`), with `Lantern.Reference.UpdateNextWithdrawalIndex.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_update_next_withdrawal_index.Equal`): `Lantern.X86_64.lantern_update_next_withdrawal_index.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 10`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_update_next_withdrawal_index.Equal`): `Lantern.ARM64.lantern_update_next_withdrawal_index.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 12`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_update_next_withdrawal_index.Equal`): `Lantern.RISCV64.lantern_update_next_withdrawal_index.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 14`, `stackBound = 0`).

## Function `lantern_update_pending_partial_withdrawals`

Drops the first processed_partial_withdrawals_count pending partial withdrawals.

### Signature

```
lantern_update_pending_partial_withdrawals(state, processed_partial_withdrawals_count) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `processed_partial_withdrawals_count` | input | u64 |

### Returns

- `LANTERN_OK`, always.

### Caller must

- `state` is a valid `BeaconState` value for the selected fork and preset. Its queue header holds the byte offset from the start of the state and the record count. The array starts after the header and fits within the state allocation.
- Pass the number to drop by pointer to a separate u64. Both pointers and the queue offset must be aligned to eight bytes. The queue header and request are public.

### Function does

- A zero request leaves the state unchanged. A request at least as large as the count empties the queue. Otherwise, the function copies the retained records forward in order, preserving the offset and all bytes outside the count and the new live array.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- The x86-64 return address uses eight stack bytes. ARM64 and RISC-V use none.
- With `n` records remaining, at most 16 + 14 × n instructions on x86-64 and ARM64, or 17 + 14 × n on RISC-V, including return.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_update_pending_partial_withdrawals` in the object of electra to gloas, with `_` before it on macOS; `lantern_update_pending_partial_withdrawals` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `processed_partial_withdrawals_count`.

### Reference

- [UpdatePendingPartialWithdrawals.spec](../../lean/Reference/LanternReference/UpdatePendingPartialWithdrawals.lean) specializes the shared queue operation. [`partialAgreement`](../../lean/Reference/LanternReference/WithdrawalQueue.lean) proves that the resulting count and all retained records agree with pinned ETHLIB’s `updatePendingPartialWithdrawals`.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_update_pending_partial_withdrawals/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_update_pending_partial_withdrawals/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_update_pending_partial_withdrawals/Statement.lean) cover the result, memory bounds, frame, ABI, effects and termination. Each ISA checks non-vacuity and both traces.
- [Linked checks](../../tests/runner/check_update_pending_partial_withdrawals_linked.py) bind the public entries to the proved code. [Vectors](../../tests/runner/update_pending_partial_withdrawals.c) cover both presets on Electra, Fulu and Gloas.

### Performance

The section 9 candidate copies one 24-byte record per iteration in the leaf routine. The benchmark compared linked Gloas code from `282b2326` with the candidate. Each trial cycled through queues of one to eight records in a hot buffer, dropping one record per call. The order of the two versions alternated between trials. The candidate was faster in all 15 paired trials per preset. Median nanoseconds per call are listed for mainnet and then minimal.

- AMD EPYC 4345P, Linux x86-64, four million calls per trial — 4.783 to 2.370, 4.810 to 2.382.
- Apple M5, macOS ARM64, four million calls per trial — 9.741 to 1.875, 9.450 to 1.808.
- QEMU RISC-V on the EPYC host, 450,000 calls per trial — 60.133 to 32.722, 61.114 to 33.253. These times measure emulation.

## Function `lantern_update_next_withdrawal_validator_index`

After a full payload, the validator after the last withdrawal; else MAX_VALIDATORS_PER_WITHDRAWALS_SWEEP further, modulo the validator count.

### Signature

```
lantern_update_next_withdrawal_validator_index(state, withdrawals) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `withdrawals` | input | `Withdrawals` value |

### Returns

- `LANTERN_OK`, always.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range, readable and writable across its fixed prefix (`beaconStateMinBytes preset fork`), 8-byte aligned (`state % 8 = 0`), with `state + beaconStateMinBytes <= 2^64`, for a supported fork in `capella..gloas`.
- `state.validators_count > 0`.
- `withdrawals` is a valid 8-byte aligned (`withdrawals % 8 = 0`) `Withdrawals` value with `listCount <= MAX_WITHDRAWALS_PER_PAYLOAD`, readable across `24 + listCount * 48` bytes (`withdrawals + 24 + listCount * 48 <= 2^64`), and disjoint (`Apart`) from `state`.
- When `listCount = MAX_WITHDRAWALS_PER_PAYLOAD`, `last_validator_index + 1 < 2^64`; otherwise `state.next_withdrawal_validator_index + MAX_VALIDATORS_PER_WITHDRAWALS_SWEEP < 2^64`.

### Function does

- Updates `state.next_withdrawal_validator_index` (`offset +0x81270`/`+0x81280` on `mainnet`, `+0x3870`/`+0x3880` on `minimal`) to match `EthLib.Consensus.Transition.Withdrawals.updateNextWithdrawalValidatorIndex` (`(last_validator_index + 1) % validators_count` when `listCount = MAX_WITHDRAWALS_PER_PAYLOAD`, else `(next_withdrawal_validator_index + MAX_VALIDATORS_PER_WITHDRAWALS_SWEEP) % validators_count`).
- Leaves every other byte in `state` unchanged and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_update_next_withdrawal_validator_index` in the object of capella to gloas, with `_` before it on macOS; `lantern_update_next_withdrawal_validator_index` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `withdrawals`.

### Reference

- `lean/Reference/LanternReference/UpdateNextWithdrawalValidatorIndex.lean`: `Lantern.Reference.UpdateNextWithdrawalValidatorIndex.spec` backed by `ImportedEthLib` (`EthLib.Consensus.Transition.Withdrawals.updateNextWithdrawalValidatorIndex`), with `Lantern.Reference.UpdateNextWithdrawalValidatorIndex.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_update_next_withdrawal_validator_index.Equal`): `Lantern.X86_64.lantern_update_next_withdrawal_validator_index.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 13`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_update_next_withdrawal_validator_index.Equal`): `Lantern.ARM64.lantern_update_next_withdrawal_validator_index.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 19`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_update_next_withdrawal_validator_index.Equal`): `Lantern.RISCV64.lantern_update_next_withdrawal_validator_index.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 21`, `stackBound = 0`).

## Function `lantern_get_builder_withdrawals`

A withdrawal for each builder pending withdrawal, in order, up to MAX_WITHDRAWALS_PER_PAYLOAD - 1 with prior_withdrawals.

### Signature

```
lantern_get_builder_withdrawals(state, withdrawal_index, prior_withdrawals, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `withdrawal_index` | input | u64 |
| `prior_withdrawals` | input | `Withdrawals` value |
| `out` | output | `WithdrawalsSweep` |

### Returns

- `LANTERN_INVALID_OVERFLOW` if the next withdrawal index would exceed the u64 range.
- `LANTERN_OK`: `out` holds the result.
- `LANTERN_INVALID_WITHDRAWALS_LIMIT`: prior_withdrawals is above MAX_WITHDRAWALS_PER_PAYLOAD - 1.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Supply eight-byte-aligned arguments. Reserve a disjoint output of 808 bytes on mainnet or 232 bytes on minimal.

### Function does

- Check the prior count first. Take the queue prefix that fits the remaining limit, preserving order. Check that the next index fits before writing anything.
- On success, write the next index, processed count and list header followed by the selected records. Zero the four padding bytes after each address and leave unused records untouched. Both failure statuses leave the entire output unchanged.
- Each withdrawal has the builder index with BUILDER_INDEX_FLAG as its validator index, the fee recipient as its address and the pending withdrawal's amount.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), zero on ARM64 and RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_builder_withdrawals` in the object of gloas, with `_` before it on macOS; `lantern_get_builder_withdrawals` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `withdrawal_index`, `prior_withdrawals`, `out`.

## Function `lantern_get_builder_balance_after_withdrawals`

A builder's balance less the amounts of withdrawals to it, at least 0.

### Signature

```
lantern_get_builder_balance_after_withdrawals(state, builder_index, withdrawals, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `builder_index` | input | u64 |
| `withdrawals` | input | `Withdrawals` value |
| `out` | output | u64: Gwei |

### Returns

- `LANTERN_OK` (`0`): `out` holds `saturating_sub(state.builders[*builder_index].balance, sum)`.
- `LANTERN_INVALID_VALIDATOR_INDEX` (`31`): `*builder_index >= state.builders.count` (`out` unchanged).
- `LANTERN_INVALID_OVERFLOW` (`4`): `*builder_index < state.builders.count` and the withdrawn sum passes 2^64 - 1 (`out` unchanged).

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range, `state % 8 == 0`, `Fits state (beaconStateMinBytes preset)`, `builders` `PartRef` at `buildersOffset preset` (`0x29c4f8` mainnet, `0x2978` minimal) has 8-byte aligned offset `>= beaconStateMinBytes preset` (`0x29c508` mainnet, `0x2988` minimal), and `Fits (state + builders.offset) (96 * builders.count)`.
- Pass the `gloas` fork, a valid readable 8-byte `u64` pointer (`builder_index`) with `builder_index % 8 == 0` and `Fits builder_index 8`, a valid readable `Withdrawals` list pointer (`withdrawals`) with `withdrawals % 8 == 0` and `Fits withdrawals (24 + withdrawals.count * 48)`, and a valid writable 8-byte `u64` output pointer (`out`) with `out % 8 == 0`, `Fits out 8`, and `out` byte-disjoint from `state`'s fixed prefix, `state.builders`, `builder_index`, and `withdrawals`.
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Reads `*builder_index` (`+0`), `state.builders.count` (`+0x29c500` mainnet / `+0x2980` minimal), and `state.builders.offset` (`+0x29c4f8` mainnet / `+0x2978` minimal); if `*builder_index >= state.builders.count`, returns `LANTERN_INVALID_VALIDATOR_INDEX` (`31`) without writing `out`.
- Computes `named_validator_index = *builder_index | (1 << 40)` (`BUILDER_INDEX_FLAG`), reads `withdrawals.count` (`+16`), and iterates over each 48-byte `Withdrawal` entry starting at `withdrawals + 24`, adding `withdrawal.amount` (`+40`) whenever `withdrawal.validator_index` (`+8`) equals `named_validator_index` and returning `LANTERN_INVALID_OVERFLOW` (`4`) without writing `out` if the running sum reaches `2^64`.
- Reads `state.builders[*builder_index].balance` (`state + state.builders.offset + 96 * (*builder_index) + 0x48`), clamps `balance - sum` at `0` when `sum > balance`, writes the result as an 8-byte little-endian `u64` to `out`, and returns `LANTERN_OK` (`0`), matching `EthLib.Consensus.getBuilderBalanceAfterWithdrawals` across `mainnet`/`minimal` presets in `gloas` (with upfront `getBuilder` index validation).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_builder_balance_after_withdrawals` in the object of gloas, with `_` before it on macOS; `lantern_get_builder_balance_after_withdrawals` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `builder_index`, `withdrawals`, `out`.

### Reference

- `lean/Reference/LanternReference/GetBuilderBalanceAfterWithdrawals.lean`: `Lantern.Reference.GetBuilderBalanceAfterWithdrawals.spec` backed by `ImportedEthLib` (`EthLib.Consensus.getBuilderBalanceAfterWithdrawals` and `EthLib.Consensus.getBuilder`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_get_builder_balance_after_withdrawals.Equal`): `Lantern.X86_64.lantern_get_builder_balance_after_withdrawals.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 19 + 9 * withdrawalsCount m a`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_get_builder_balance_after_withdrawals.Equal`): `Lantern.ARM64.lantern_get_builder_balance_after_withdrawals.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = (mainnet => 23 | minimal => 19) + 10 * withdrawalsCount m a`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_get_builder_balance_after_withdrawals.Equal`): `Lantern.RISCV64.lantern_get_builder_balance_after_withdrawals.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 28 + 10 * withdrawalsCount m a`, `stackBound = 0`).

## Function `lantern_get_builders_sweep_withdrawals`

The withdrawals of up to MAX_BUILDERS_PER_WITHDRAWALS_SWEEP builders from next_withdrawal_builder_index.

### Signature

```
lantern_get_builders_sweep_withdrawals(state, withdrawal_index, prior_withdrawals, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `withdrawal_index` | input | u64 |
| `prior_withdrawals` | input | `Withdrawals` value |
| `scratch` | scratch | `Scratch`: 8 + the bytes of a `Withdrawals` value, capacity checked on entry |
| `out` | output | `WithdrawalsSweep` |

### Returns

- `LANTERN_INVALID_OVERFLOW` if the next withdrawal index would exceed the u64 range.
- `LANTERN_OK`: `out` holds the result.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short.
- `LANTERN_INVALID_VALIDATOR_INDEX`: next_withdrawal_builder_index names no builder.
- `LANTERN_INVALID_WITHDRAWALS_LIMIT`: prior_withdrawals is above MAX_WITHDRAWALS_PER_PAYLOAD - 1.
- `LANTERN_INVALID_OVERFLOW`: a withdrawn sum passes 2^64 - 1.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.
- Supply eight-byte-aligned arguments. Reserve a disjoint output of 808 bytes on mainnet or 232 bytes on minimal.

### Function does

- Check scratch capacity first (800 bytes on mainnet, 224 on minimal). Reject an excessive prior count before writing. The sweep reads the prior list and the new output records directly and leaves scratch unchanged.
- Visit builders in circular order. Stop at the sweep bound, the builder count or a combined withdrawal count of MAX_WITHDRAWALS_PER_PAYLOAD minus one. Check the sum of earlier withdrawals for each builder before testing eligibility.
- A builder whose withdrawable epoch is at or before the current epoch, with a balance after the withdrawals so far above 0, withdraws that balance to its execution address.
- On success, return the next withdrawal index, the number of builders visited and the emitted list. Zero the four padding bytes following each address. An invalid index or arithmetic overflow can leave a partial output. Discard it on error.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), zero on ARM64 and RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_builders_sweep_withdrawals` in the object of gloas, with `_` before it on macOS; `lantern_get_builders_sweep_withdrawals` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `withdrawal_index`, `prior_withdrawals`, `scratch`, `out`.

## Function `lantern_update_payload_expected_withdrawals`

Writes the withdrawals into state.payload_expected_withdrawals.

### Signature

```
lantern_update_payload_expected_withdrawals(state, withdrawals) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `withdrawals` | input | `Withdrawals` value |

### Returns

- `LANTERN_OK`: done.
- `LANTERN_BUFFER_TOO_SMALL`: the part has no room for the withdrawals; `state` is unchanged.

### Caller must

- Supply two disjoint, eight-byte-aligned regions that fit in the address space. The Gloas state is writable and the withdrawal list is readable.
- Provide a valid state whose last part starts at an aligned offset after the fixed fields and at or before the declared end. The declared size fits in the independently established state extent.
- Provide a valid list of at most `MAX_WITHDRAWALS_PER_PAYLOAD` withdrawals. Its 24-byte header and all 48-byte entries fit in the input region.

### Function does

- Compare the space from the last part's offset to the declared end of state against 48 times the list count. On shortage, return `LANTERN_BUFFER_TOO_SMALL` before any write.
- On success, replace the count and copy the entries in order, including their padding.

### Function never

- Calls another function, makes an OS call or retains a pointer.

### Effects

- All inputs are public. Only the count word and the copied entries of `state.payload_expected_withdrawals` may change. On error every byte is unchanged.

### Limits

- Stack of its own is eight bytes on x86-64 including the return address and zero on ARM64 and RISC-V. No scratch space is required.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_update_payload_expected_withdrawals` in the object of gloas, with `_` before it on macOS; `lantern_update_payload_expected_withdrawals` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `withdrawals`.

### Reference

[UpdatePayloadExpectedWithdrawals](../../lean/Reference/LanternReference/UpdatePayloadExpectedWithdrawals.lean) decodes each withdrawal and uses [ETHLIB updatePayloadExpectedWithdrawals](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Transition/Withdrawals.lean). The [shared proof](../../lean/Proofs/LanternProofs/UpdatePayloadExpectedWithdrawals.lean) shows that the copied bytes represent exactly the ETHLIB list for every initial Gloas state.

### Proofs

- [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_update_payload_expected_withdrawals/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_update_payload_expected_withdrawals/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_update_payload_expected_withdrawals/Statement.lean) cover both presets.
- The [linked check](../../tests/runner/check_update_payload_expected_withdrawals_linked.py) verifies the leaf bytes, the argument setup in `lantern_process_withdrawals`, the call destination and the branch on nonzero status. RISC-V uses a common address displacement into Sail RAM.

### Test vectors

[The generator](../../tests/generator/update_payload_expected_withdrawals.py) covers every permitted list length, zero space, one word short, exact fits and spare capacity. [ETHLIB replay](../../tests/runner/update_payload_expected_withdrawals_reference.sh) checks the typed withdrawals and room decision for both presets. [The harness](../../tests/runner/update_payload_expected_withdrawals.c) checks status, count, padding, canaries and ABI with a read-only input.

### Performance

Inlining the copy eliminates a call and stack frame. ARM64 and RISC-V copy six words per withdrawal. On Linux x86-64 mainnet, pinned to logical CPU 12 of an AMD EPYC 4345P, median times for zero, one and sixteen entries fell from 2.71, 2.67 and 11.55 ns to 2.43, 2.41 and 11.25 ns. Ten alternating pairs of one million calls followed a warm-up pair. The ranges were disjoint in all three cases. These measurements cover only this workload and processor.

## Function `lantern_update_builder_pending_withdrawals`

Drops the first processed_builder_withdrawals_count builder pending withdrawals.

### Signature

```
lantern_update_builder_pending_withdrawals(state, processed_builder_withdrawals_count) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `processed_builder_withdrawals_count` | input | u64 |

### Returns

- `LANTERN_OK`, always.

### Caller must

- `state` is a valid `BeaconState` value for the selected fork and preset. Its queue header holds the byte offset from the start of the state and the record count. The array starts after the header and fits within the state allocation.
- Pass the number to drop by pointer to a separate u64. Both pointers and the queue offset must be aligned to eight bytes. The queue header and request are public.

### Function does

- A zero request leaves the state unchanged. A request at least as large as the count empties the queue. Otherwise, the function copies the retained records forward in order, preserving the offset and all bytes outside the count and the new live array.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- The x86-64 return address uses eight stack bytes. ARM64 and RISC-V use none.
- With `n` records remaining, at most 16 + 14 × n instructions on x86-64 and ARM64, or 17 + 14 × n on RISC-V, including return.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_update_builder_pending_withdrawals` in the object of gloas, with `_` before it on macOS; `lantern_update_builder_pending_withdrawals` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `processed_builder_withdrawals_count`.

### Reference

- [UpdateBuilderPendingWithdrawals.spec](../../lean/Reference/LanternReference/UpdateBuilderPendingWithdrawals.lean) specializes the shared queue operation. [`builderAgreement`](../../lean/Reference/LanternReference/WithdrawalQueue.lean) proves that the resulting count and all retained records agree with pinned ETHLIB’s `updateBuilderPendingWithdrawals`.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_update_builder_pending_withdrawals/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_update_builder_pending_withdrawals/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_update_builder_pending_withdrawals/Statement.lean) cover the result, memory bounds, frame, ABI, effects and termination. Each ISA checks non-vacuity and both traces.
- [Linked checks](../../tests/runner/check_update_builder_pending_withdrawals_linked.py) bind the public entries to the proved code. [Vectors](../../tests/runner/update_builder_pending_withdrawals.c) cover both presets on Gloas.

### Performance

The section 9 candidate copies one 40-byte record per iteration in the leaf routine. The benchmark compared linked Gloas code from `282b2326` with the candidate. Each trial cycled through queues of one to eight records in a hot buffer, dropping one record per call. The order of the two versions alternated between trials. The candidate was faster in all 15 paired trials per preset. Median nanoseconds per call are listed for mainnet and then minimal.

- AMD EPYC 4345P, Linux x86-64, four million calls per trial — 6.722 to 3.269, 6.721 to 3.269.
- Apple M5, macOS ARM64, four million calls per trial — 9.973 to 2.485, 9.405 to 2.470.
- QEMU RISC-V on the EPYC host, 450,000 calls per trial — 65.310 to 35.612, 35.590 to 20.669. These times measure emulation.

## Function `lantern_update_next_withdrawal_builder_index`

Moves the builder sweep start by processed_builders_sweep_count, modulo the builder count, when there are builders.

### Signature

```
lantern_update_next_withdrawal_builder_index(state, processed_builders_sweep_count) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `processed_builders_sweep_count` | input | u64 |

### Returns

- `LANTERN_OK`: done.
- `LANTERN_INVALID_OVERFLOW`: the sum passes 2^64 - 1; `state` is unchanged.

### Caller must

- Supported fork: `gloas` (`mainnet` and `minimal`).
- `state` is a valid `BeaconState` value (`include/types.inc`) with every PartRef in range, 8-byte aligned (`state % 8 == 0`), fitting in 64-bit address space through `next_withdrawal_builder_index + 8` (`Fits state (beaconStateMinBytes preset)`: `0x29c510` mainnet / `0x2990` minimal).
- `processed_builders_sweep_count` is an 8-byte aligned `u64*` pointer (`processed_builders_sweep_count % 8 == 0`) fitting 8 bytes in 64-bit address space (`Fits processed_builders_sweep_count 8`) and byte-disjoint from `state` (`Apart state (beaconStateMinBytes preset) processed_builders_sweep_count 8`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with stack/return alignment and disjoint code, stack, and writable `state` regions.

### Function does

- Reads `state.builders.count` at `state + buildersCountOffset preset` (`0x29c500` mainnet / `0x2980` minimal).
- When `builders.count == 0`, leaves `state` unchanged and returns `LANTERN_OK` (`0`).
- When `0 < builders.count`, reads `cur := state.next_withdrawal_builder_index` at `state + nextWithdrawalBuilderIndexOffset preset` (`0x29c508` mainnet / `0x2988` minimal) and `sweep := *processed_builders_sweep_count`. If `2^64 <= cur + sweep`, leaves `state` unchanged and returns `LANTERN_INVALID_OVERFLOW` (`4`). Otherwise writes `(cur + sweep) % builders.count` as an 8-byte little-endian `u64` to `state.next_withdrawal_builder_index`, preserves all other bytes in `state`, and returns `LANTERN_OK` (`0`), matching `EthLib.Consensus.updateNextWithdrawalBuilderIndex`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_update_next_withdrawal_builder_index` in the object of gloas, with `_` before it on macOS; `lantern_update_next_withdrawal_builder_index` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `processed_builders_sweep_count`.

### Reference

- `lean/Reference/LanternReference/UpdateNextWithdrawalBuilderIndex.lean`: `Lantern.Reference.UpdateNextWithdrawalBuilderIndex.spec` backed by `ImportedEthLib` (`EthLib.Consensus.updateNextWithdrawalBuilderIndex`), with `Lantern.Reference.UpdateNextWithdrawalBuilderIndex.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_update_next_withdrawal_builder_index.Equal`): `Lantern.X86_64.lantern_update_next_withdrawal_builder_index.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 11`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_update_next_withdrawal_builder_index.Equal`): `Lantern.ARM64.lantern_update_next_withdrawal_builder_index.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 17`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_update_next_withdrawal_builder_index.Equal`): `Lantern.RISCV64.lantern_update_next_withdrawal_builder_index.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 19`, `stackBound = 0`).

## Function `lantern_is_fully_withdrawable_validator`

Execution credentials, withdrawable_epoch at most epoch, and a balance above 0.

### Signature

```
lantern_is_fully_withdrawable_validator(validator, balance, epoch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `validator` | input | `Validator` |
| `balance` | input | u64: Gwei |
| `epoch` | input | u64 |
| `out` | output | u64: 1 or 0 |

### Returns

- `LANTERN_OK`, always.

### Caller must

- Invoke for a supported fork in `capella..gloas` (`isSupportedFork a.fork = true`).
- Pass valid, readable 8-byte-aligned pointers for `validator` (`128`-byte `Validator`), `balance` (`8`-byte `u64`), and `epoch` (`8`-byte `u64`), and a valid, writable 8-byte-aligned pointer for `out` (`8`-byte `u64`), each fitting within 64-bit address space (`Fits validator 128`, `Fits balance 8`, `Fits epoch 8`, `Fits out 8`), with `out` disjoint from `validator`, `balance`, and `epoch` (`Apart out 8 validator 128`, `Apart out 8 balance 8`, `Apart out 8 epoch 8`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Dispatches on fork: in `capella..deneb`, calls `lantern_has_eth1_withdrawal_credential(validator, &cred)`; in `electra..gloas`, calls `lantern_has_execution_withdrawal_credential(validator, &cred)` on a local stack slot.
- Checks `cred != 0`, `validator.withdrawable_epoch <= *epoch`, and `*balance > 0`, writing `1` if all three hold and `0` otherwise (`EthLib.Consensus.isFullyWithdrawableValidator`) as an 8-byte little-endian `u64` to `out`, leaving all other non-stack memory unchanged, and returning `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 64 bytes on ARM64, 64 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_is_fully_withdrawable_validator` in the object of capella to gloas, with `_` before it on macOS; `lantern_is_fully_withdrawable_validator` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `validator`, `balance`, `epoch`, `out`.

### Reference

- `lean/Reference/LanternReference/IsFullyWithdrawableValidator.lean`: `Lantern.Reference.IsFullyWithdrawableValidator.spec` backed by `ImportedEthLib` (`EthLib.Consensus.isFullyWithdrawableValidator`), with `Lantern.Reference.IsFullyWithdrawableValidator.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_is_fully_withdrawable_validator.Equal`): `Lantern.X86_64.lantern_is_fully_withdrawable_validator.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = if isElectraOrLater then (if hasEth1Bool then 41 else 49) else 28`, `stackBound = if isElectraOrLater then 120 else 72`).
- **ARM64** (`LanternProofs.ARM64.lantern_is_fully_withdrawable_validator.Equal`): `Lantern.ARM64.lantern_is_fully_withdrawable_validator.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = if isElectraOrLater then (if hasEth1Bool then 38 else 49) else 26`, `stackBound = if isElectraOrLater then 128 else 64`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_is_fully_withdrawable_validator.Equal`): `Lantern.RISCV64.lantern_is_fully_withdrawable_validator.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = (if isElectraOrLater then (if hasEth1Bool then 21 else 36) else 6) + 24 + (if withdrawable_epoch <= epoch then 0 else 1) + (if 0 < balance then 0 else 1)`, `stackBound = if isElectraOrLater then 128 else 64`).

## Function `lantern_is_partially_withdrawable_validator`

Execution credentials, the maximum effective balance, and a balance above it.

### Signature

```
lantern_is_partially_withdrawable_validator(validator, balance, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `validator` | input | `Validator` |
| `balance` | input | u64: Gwei |
| `out` | output | u64: 1 or 0 |

### Returns

- `LANTERN_OK`, always.

### Caller must

- Pass a supported fork (`capella..gloas`), a valid readable 128-byte `Validator` pointer (`validator`), a valid readable 8-byte `u64` pointer (`balance`), and a valid writable 8-byte `u64` pointer (`out`), each 8-byte aligned (`validator % 8 == 0`, `balance % 8 == 0`, `out % 8 == 0`), fitting within 64-bit address space (`Fits validator 128`, `Fits balance 8`, `Fits out 8`), with `out` disjoint from `validator` and `balance` (`Apart out 8 validator 128`, `Apart out 8 balance 8`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- On Capella and Deneb, calls `lantern_has_eth1_withdrawal_credential(validator, &tmp)` on a stack slot; if `tmp != 0`, compares `validator.effective_balance == 32000000000` (`MAX_EFFECTIVE_BALANCE`) and `*balance > 32000000000`, storing `1` or `0` (`u64`) to `out`.
- On Electra and later (`electra..gloas`), calls `lantern_has_execution_withdrawal_credential(validator, &tmp)`; if `tmp != 0`, calls `lantern_get_max_effective_balance(validator, &max_eff)` and checks `validator.effective_balance == max_eff && *balance > max_eff`, storing `1` or `0` (`u64`) to `out` (matching `EthLib.Consensus.isPartiallyWithdrawableValidator`), leaving all other non-stack memory unchanged, and returning `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 64 bytes on ARM64, 64 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_is_partially_withdrawable_validator` in the object of capella to gloas, with `_` before it on macOS; `lantern_is_partially_withdrawable_validator` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `validator`, `balance`, `out`.

### Reference

- `lean/Reference/LanternReference/IsPartiallyWithdrawableValidator.lean`: `Lantern.Reference.IsPartiallyWithdrawableValidator.spec` backed by `ImportedEthLib` (`EthLib.Consensus.isPartiallyWithdrawableValidator`), with `Lantern.Reference.IsPartiallyWithdrawableValidator.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_is_partially_withdrawable_validator.Equal`): `Lantern.X86_64.lantern_is_partially_withdrawable_validator.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 71`, `stackBound = 120`).
- **ARM64** (`LanternProofs.ARM64.lantern_is_partially_withdrawable_validator.Equal`): `Lantern.ARM64.lantern_is_partially_withdrawable_validator.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = if 5 <= fork then (if hasEth1Bool then 72 else 83) else 31`, `stackBound = 128`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_is_partially_withdrawable_validator.Equal`): `Lantern.RISCV64.lantern_is_partially_withdrawable_validator.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = if 5 <= fork then 26 + gmb.stepBound + exec.stepBound + tailExtraSteps else 33 + tailExtraSteps`, `stackBound = 128`).

## Function `lantern_has_eth1_withdrawal_credential`

The first credential byte is ETH1_ADDRESS_WITHDRAWAL_PREFIX.

### Signature

```
lantern_has_eth1_withdrawal_credential(validator, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `validator` | input | `Validator` |
| `out` | output | u64: 1 or 0 |

### Returns

- `LANTERN_OK`, always.

### Caller must

- Pass a valid, readable 128-byte `Validator` pointer (`validator`) and a valid, writable 8-byte `u64` pointer (`out`), each 8-byte aligned (`validator % 8 == 0`, `out % 8 == 0`), fitting within 64-bit address space (`Fits validator 128`, `Fits out 8`), and disjoint (`Apart out 8 validator 128`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Reads byte `withdrawal_credentials[0]` at `validator + 48`, writes `(if byte == 0x01 then 1 else 0)` (`EthLib.Consensus.Credentials.hasEth1WithdrawalCredential`) as an 8-byte little-endian `u64` to `out`, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_has_eth1_withdrawal_credential` in the object of capella to gloas, with `_` before it on macOS; `lantern_has_eth1_withdrawal_credential` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `validator`, `out`.

### Reference

- `lean/Reference/LanternReference/HasEth1WithdrawalCredential.lean`: `Lantern.Reference.HasEth1WithdrawalCredential.spec` backed by `ImportedEthLib` (`EthLib.Consensus.Credentials.hasEth1WithdrawalCredential`, `ETH1_ADDRESS_WITHDRAWAL_PREFIX = 0x01`), with `Lantern.Reference.HasEth1WithdrawalCredential.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_has_eth1_withdrawal_credential.Equal`): `Lantern.X86_64.lantern_has_eth1_withdrawal_credential.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 6`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_has_eth1_withdrawal_credential.Equal`): `Lantern.ARM64.lantern_has_eth1_withdrawal_credential.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 6`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_has_eth1_withdrawal_credential.Equal`): `Lantern.RISCV64.lantern_has_eth1_withdrawal_credential.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 6`, `stackBound = 0`).

## Function `lantern_has_execution_withdrawal_credential`

lantern_has_eth1_withdrawal_credential or lantern_has_compounding_withdrawal_credential.

### Signature

```
lantern_has_execution_withdrawal_credential(validator, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `validator` | input | `Validator` |
| `out` | output | u64: 1 or 0 |

### Returns

- `LANTERN_OK`, always.

### Caller must

- Pass a valid, readable 128-byte `Validator` pointer (`validator`) and a valid, writable 8-byte `u64` pointer (`out`), each 8-byte aligned (`validator % 8 == 0`, `out % 8 == 0`), fitting within 64-bit address space (`Fits validator 128`, `Fits out 8`), and disjoint (`Apart out 8 validator 128`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Calls `lantern_has_eth1_withdrawal_credential(validator, &tmp)` on a stack slot; if `tmp != 0`, stores `1` (`u64`) to `out` and returns `LANTERN_OK`. Otherwise calls `lantern_has_compounding_withdrawal_credential(validator, out)` (which delegates to `lantern_is_compounding_withdrawal_credential(validator + 48, out)`), writing `1` if `validator.withdrawal_credentials[0]` is `0x01` or `0x02` (`EthLib.Consensus.Credentials.hasExecutionWithdrawalCredential`) and `0` otherwise as an 8-byte little-endian `u64` to `out`, leaving all other non-stack memory unchanged, and returning `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 48 bytes on x86-64 (return address included), 48 bytes on ARM64, 48 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_has_execution_withdrawal_credential` in the object of electra to gloas, with `_` before it on macOS; `lantern_has_execution_withdrawal_credential` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `validator`, `out`.

### Reference

- `lean/Reference/LanternReference/HasExecutionWithdrawalCredential.lean`: `Lantern.Reference.HasExecutionWithdrawalCredential.spec` backed by `ImportedEthLib` (`EthLib.Consensus.Credentials.hasExecutionWithdrawalCredential`), with `Lantern.Reference.HasExecutionWithdrawalCredential.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_has_execution_withdrawal_credential.Equal`): `Lantern.X86_64.lantern_has_execution_withdrawal_credential.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 27`, `stackBound = 56`).
- **ARM64** (`LanternProofs.ARM64.lantern_has_execution_withdrawal_credential.Equal`): `Lantern.ARM64.lantern_has_execution_withdrawal_credential.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = if hasEth1Bool then 18 else 29`, `stackBound = 64`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_has_execution_withdrawal_credential.Equal`): `Lantern.RISCV64.lantern_has_execution_withdrawal_credential.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = if hasEth1Bool then 21 else 36`, `stackBound = 64`).

## Function `lantern_is_eligible_for_partial_withdrawals`

Not exiting, an effective balance of at least MIN_ACTIVATION_BALANCE, and a balance above it.

### Signature

```
lantern_is_eligible_for_partial_withdrawals(validator, balance, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `validator` | input | `Validator` |
| `balance` | input | u64: Gwei |
| `out` | output | u64: 1 or 0 |

### Returns

- `LANTERN_OK`, always.

### Caller must

- Pass a supported fork (`electra..gloas`), a valid readable 128-byte `Validator` pointer (`validator`), a valid readable 8-byte `u64` pointer (`balance`), and a valid writable 8-byte `u64` pointer (`out`), each 8-byte aligned (`validator % 8 == 0`, `balance % 8 == 0`, `out % 8 == 0`), fitting within 64-bit address space (`Fits validator 128`, `Fits balance 8`, `Fits out 8`), with `out` disjoint from `validator` and `balance` (`Apart out 8 validator 128`, `Apart out 8 balance 8`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Reads `validator.exit_epoch` (`+112`), `validator.effective_balance` (`+80`), and `*balance` (`+0`), evaluates `EthLib.Consensus.isEligibleForPartialWithdrawals` (`exit_epoch == FAR_FUTURE_EPOCH && 32000000000 <= effective_balance && 32000000000 < balance`, identical across `mainnet`/`minimal` presets and `electra..gloas` forks), writes `1` or `0` as an 8-byte little-endian `u64` to `out`, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_is_eligible_for_partial_withdrawals` in the object of electra to gloas, with `_` before it on macOS; `lantern_is_eligible_for_partial_withdrawals` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `validator`, `balance`, `out`.

### Reference

- `lean/Reference/LanternReference/IsEligibleForPartialWithdrawals.lean`: `Lantern.Reference.IsEligibleForPartialWithdrawals.spec` backed by `ImportedEthLib` (`EthLib.Consensus.isEligibleForPartialWithdrawals`, `FAR_FUTURE_EPOCH`, `MIN_ACTIVATION_BALANCE = 32000000000`), with `Lantern.Reference.IsEligibleForPartialWithdrawals.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_is_eligible_for_partial_withdrawals.Equal`): `Lantern.X86_64.lantern_is_eligible_for_partial_withdrawals.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 11`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_is_eligible_for_partial_withdrawals.Equal`): `Lantern.ARM64.lantern_is_eligible_for_partial_withdrawals.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 13`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_is_eligible_for_partial_withdrawals.Equal`): `Lantern.RISCV64.lantern_is_eligible_for_partial_withdrawals.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 14`, `stackBound = 0`).

## Function `lantern_get_pending_balance_to_withdraw`

The sum of the pending partial withdrawals of validator_index.

### Signature

```
lantern_get_pending_balance_to_withdraw(state, validator_index, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `validator_index` | input | u64 |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`: `out` holds the sum.
- `LANTERN_INVALID_OVERFLOW`: the sum leaves the Uint64 range.

### Caller must

- Pass a supported fork (`electra..gloas`, `mainnet` or `minimal`).
- `state` is an 8-byte aligned `BeaconState` buffer (`state % 8 == 0`) covering its fixed prefix through `pending_partial_withdrawals` (`Fits state (beaconStateMinBytes preset fork)`: `0x29c2d8` mainnet `electra`/`fulu`, `0x29c2e8` mainnet `gloas`, `0x28d8` minimal `electra`/`fulu`, `0x28e8` minimal `gloas`).
- `state.pending_partial_withdrawals` `PartRef` points to an 8-byte aligned, non-wrapping `PendingPartialWithdrawal` array after the fixed prefix (`partOffset % 8 == 0`, `beaconStateMinBytes preset fork <= partOffset`, `Fits (state + partOffset) (24 * partCount)`).
- `validator_index` is a valid readable 8-byte aligned `u64` pointer (`validator_index % 8 == 0`, `Fits validator_index 8`).
- `out` is a valid writable 8-byte aligned `u64` pointer (`out % 8 == 0`, `Fits out 8`), byte-disjoint from `state`'s fixed prefix, `state.pending_partial_withdrawals` array, and `validator_index`.
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with stack/return alignment and disjoint code, stack, and writable `out` regions.

### Function does

- Reads `*validator_index`, `state.pending_partial_withdrawals` `PartRef.offset` (`pendingPartialWithdrawalsOffset`: `0x29c2c8` mainnet `electra`/`fulu`, `0x29c2d8` mainnet `gloas`, `0x28c8` minimal `electra`/`fulu`, `0x28d8` minimal `gloas`), and `PartRef.count` (`+8`).
- Scans `i = 0 .. partCount - 1` (`24` bytes per `PendingPartialWithdrawal`: `validator_index` at `+0`, `amount` at `+8`) accumulating `amount` for matching entries where `entry.validator_index == *validator_index`.
- If any addition overflows `u64` (`>= 2^64`), returns `LANTERN_INVALID_OVERFLOW` (`4`) immediately leaving `*out` and all memory unchanged; otherwise writes the sum as an 8-byte little-endian `u64` to `*out` and returns `LANTERN_OK` (`0`), matching `EthLib.Consensus.getPendingBalanceToWithdraw`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_pending_balance_to_withdraw` in the object of electra to gloas, with `_` before it on macOS; `lantern_get_pending_balance_to_withdraw` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `validator_index`, `out`.

### Reference

- `lean/Reference/LanternReference/GetPendingBalanceToWithdraw.lean`: `Lantern.Reference.GetPendingBalanceToWithdraw.spec` backed by `ImportedEthLib` (`EthLib.Consensus.getPendingBalanceToWithdraw`), with `Lantern.Reference.GetPendingBalanceToWithdraw.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_get_pending_balance_to_withdraw.Equal`): `Lantern.X86_64.lantern_get_pending_balance_to_withdraw.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 10 + 9 * partCount m a`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_get_pending_balance_to_withdraw.Equal`): `Lantern.ARM64.lantern_get_pending_balance_to_withdraw.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 13 + 10 * partCount m a`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_get_pending_balance_to_withdraw.Equal`): `Lantern.RISCV64.lantern_get_pending_balance_to_withdraw.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 15 + 10 * partCount m a`, `stackBound = 0`).

## Function `lantern_is_builder_index`

Whether a validator index has BUILDER_INDEX_FLAG set.

### Signature

```
lantern_is_builder_index(validator_index, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `validator_index` | input | u64 |
| `out` | output | u64: 1 or 0 |

### Returns

- `LANTERN_OK`, always.

### Caller must

- Pass a readable, 8-byte aligned, non-wrapping 8-byte `ValidatorIndex` (`u64`) pointer for `validator_index` (`Fits validator_index 8`), and a writable, 8-byte aligned, non-wrapping 8-byte `u64` pointer for `out` (`Fits out 8`), with `out` disjoint from `validator_index` (`Apart validator_index 8 out 8`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Reads the 64-bit little-endian `*validator_index`, writes `1` if `EthLib.Consensus.Builders.isBuilderIndex` holds (`(*validator_index &&& BUILDER_INDEX_FLAG) != 0`, where `BUILDER_INDEX_FLAG = 2 ^ 40 = 0x10000000000`) and `0` otherwise as an 8-byte little-endian `u64` to `out`, leaves all other memory unchanged, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_is_builder_index` in the object of gloas, with `_` before it on macOS; `lantern_is_builder_index` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `validator_index`, `out`.

### Reference

- `lean/Reference/LanternReference/IsBuilderIndex.lean`: `Lantern.Reference.IsBuilderIndex.spec` backed by `ImportedEthLib` (`EthLib.Consensus.Builders.isBuilderIndex`, `EthLib.Consensus.Constants.BUILDER_INDEX_FLAG`), with `Lantern.Reference.IsBuilderIndex.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_is_builder_index.Equal`): `Lantern.X86_64.lantern_is_builder_index.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 6`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_is_builder_index.Equal`): `Lantern.ARM64.lantern_is_builder_index.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 6`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_is_builder_index.Equal`): `Lantern.RISCV64.lantern_is_builder_index.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 6`, `stackBound = 0`).

## Function `lantern_convert_builder_index_to_validator_index`

A builder index with BUILDER_INDEX_FLAG set.

### Signature

```
lantern_convert_builder_index_to_validator_index(builder_index, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `builder_index` | input | u64 |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`, always.

### Caller must

- Pass a valid, readable 8-byte pointer for `builder_index` and a valid, writable 8-byte pointer for `out`, each 8-byte aligned (`builder_index % 8 == 0`, `out % 8 == 0`), fitting within 64-bit address space (`Fits builder_index 8`, `Fits out 8`), and disjoint from each other (`Apart builder_index 8 out 8`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Reads the 8-byte little-endian `u64` at `builder_index`, sets `BUILDER_INDEX_FLAG` (`2^40`, `EthLib.Consensus.convertBuilderIndexToValidatorIndex`), writes the resulting 8-byte little-endian `u64` to `out`, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_convert_builder_index_to_validator_index` in the object of gloas, with `_` before it on macOS; `lantern_convert_builder_index_to_validator_index` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `builder_index`, `out`.

### Reference

- `lean/Reference/LanternReference/ConvertBuilderIndexToValidatorIndex.lean`: `Lantern.Reference.ConvertBuilderIndexToValidatorIndex.spec` backed by `ImportedEthLib` (`EthLib.Consensus.convertBuilderIndexToValidatorIndex`), with `Lantern.Reference.ConvertBuilderIndexToValidatorIndex.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_convert_builder_index_to_validator_index.Equal`): `Lantern.X86_64.lantern_convert_builder_index_to_validator_index.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 5`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_convert_builder_index_to_validator_index.Equal`): `Lantern.ARM64.lantern_convert_builder_index_to_validator_index.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 5`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_convert_builder_index_to_validator_index.Equal`): `Lantern.RISCV64.lantern_convert_builder_index_to_validator_index.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 7`, `stackBound = 0`).

## Function `lantern_convert_validator_index_to_builder_index`

A validator index with BUILDER_INDEX_FLAG cleared.

### Signature

```
lantern_convert_validator_index_to_builder_index(validator_index, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `validator_index` | input | u64 |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`, always.

### Caller must

- `validator_index` points to a readable 8-byte little-endian unsigned 64-bit integer (`u64`), 8-byte aligned and non-wrapping (`Fits validator_index 8`).
- `out` points to a writable 8-byte region, 8-byte aligned, non-wrapping (`Fits out 8`), and apart from `[validator_index, validator_index + 8)` (`Apart validator_index 8 out 8`).

### Function does

- Reads the 64-bit unsigned integer at `validator_index`.
- Clears `BUILDER_INDEX_FLAG` (`2^40`, bit 40) via `EthLib.Consensus.convertValidatorIndexToBuilderIndex` and writes the resulting little-endian `u64` to `out`.
- Leaves every byte outside `[out, out + 8)` unchanged and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_convert_validator_index_to_builder_index` in the object of gloas, with `_` before it on macOS; `lantern_convert_validator_index_to_builder_index` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `validator_index`, `out`.

### Reference

- `Lantern.Reference.ConvertValidatorIndexToBuilderIndex` (`lean/Reference/LanternReference/ConvertValidatorIndexToBuilderIndex.lean`), backed by `EthLib.Consensus.convertValidatorIndexToBuilderIndex` (`ImportedEthLib`).

### Proofs

- x86-64: `Lantern.X86_64.lantern_convert_validator_index_to_builder_index.equal`, `publicTrace`, `nonVacuity` (`LanternProofs.X86_64.lantern_convert_validator_index_to_builder_index.Equal`).
- ARM64: `Lantern.ARM64.lantern_convert_validator_index_to_builder_index.equal`, `publicTrace`, `nonVacuity` (`LanternProofs.ARM64.lantern_convert_validator_index_to_builder_index.Equal`).
- RISC-V: `Lantern.RISCV64.lantern_convert_validator_index_to_builder_index.equal`, `publicTrace`, `nonVacuity` (`LanternProofs.RISCV64.lantern_convert_validator_index_to_builder_index.Equal`).

## Function `lantern_is_builder_withdrawal_credential`

The first credential byte is BUILDER_WITHDRAWAL_PREFIX.

### Signature

```
lantern_is_builder_withdrawal_credential(withdrawal_credentials, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `withdrawal_credentials` | input | Bytes32 |
| `out` | output | u64: 1 or 0 |

### Returns

- `LANTERN_OK`, always.

### Caller must

- Pass a readable, 8-byte aligned, non-wrapping 32-byte `Bytes32` pointer for `withdrawal_credentials` (`withdrawal_credentials % 8 == 0`, `Fits withdrawal_credentials 32`) and a writable, 8-byte aligned, non-wrapping 8-byte `u64` pointer for `out` (`out % 8 == 0`, `Fits out 8`), with `out` byte-disjoint from `withdrawal_credentials` (`Apart out 8 withdrawal_credentials 32`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Reads byte `0` at `withdrawal_credentials`, writes `1` if `withdrawal_credentials[0] == BUILDER_WITHDRAWAL_PREFIX` (`0xb0`, `EthLib.Consensus.isBuilderWithdrawalCredential`) and `0` otherwise as an 8-byte little-endian `u64` to `out`, leaves all other memory unchanged, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_is_builder_withdrawal_credential` in the object of gloas, with `_` before it on macOS; `lantern_is_builder_withdrawal_credential` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `withdrawal_credentials`, `out`.

### Reference

- `Lantern.Reference.IsBuilderWithdrawalCredential` (`lean/Reference/LanternReference/IsBuilderWithdrawalCredential.lean`), backed by `EthLib.Consensus.isBuilderWithdrawalCredential` (`ImportedEthLib`), with `Lantern.Reference.IsBuilderWithdrawalCredential.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- x86-64: `Lantern.X86_64.lantern_is_builder_withdrawal_credential.equal`, `publicTrace`, `nonVacuity` (`LanternProofs.X86_64.lantern_is_builder_withdrawal_credential.Equal`).
- ARM64: `Lantern.ARM64.lantern_is_builder_withdrawal_credential.equal`, `publicTrace`, `nonVacuity` (`LanternProofs.ARM64.lantern_is_builder_withdrawal_credential.Equal`).
- RISC-V: `Lantern.RISCV64.lantern_is_builder_withdrawal_credential.equal`, `publicTrace`, `nonVacuity` (`LanternProofs.RISCV64.lantern_is_builder_withdrawal_credential.Equal`).

## Function `lantern_is_active_builder`

A builder whose deposit epoch is finalized and who has not started an exit.

### Function does

- Reads `builders_count = u64(state + buildersCountOffset(preset))` and `idx = u64(builder_index)`.
- If `idx >= builders_count`, returns `LANTERN_INVALID_VALIDATOR_INDEX` (31) without writing `out`.
- Otherwise computes `builders_part = u64(state + buildersOffset(preset))` and `builder_addr = state + builders_part + idx * 96`, reads `deposit_epoch = u64(builder_addr + 0x50)` and `finalized_epoch = u64(state + finalizedCheckpointEpochOffset(preset))`, writes `0` to `out`, and if `deposit_epoch < finalized_epoch`, reads `withdrawable_epoch = u64(builder_addr + 0x58)` and writes `1` to `out` when `withdrawable_epoch == FAR_FUTURE_EPOCH` (`0xffffffffffffffff`; otherwise `0`). Returns `LANTERN_OK` (0).
- Matches `EthLib.Consensus.isActiveBuilder`.

### Signature

```
lantern_is_active_builder(state, builder_index, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `builder_index` | input | u64 |
| `out` | output | u64: 1 or 0 |

### Returns

- `LANTERN_OK` (0): `out` holds `1` (`deposit_epoch < finalized_epoch && withdrawable_epoch == FAR_FUTURE_EPOCH`) or `0`.
- `LANTERN_INVALID_VALIDATOR_INDEX` (31): `builder_index` names no builder (`idx >= builders_count`); `out` is not written.

### Caller must

- `state` is 8-byte aligned and fits `beaconStateMinBytes(preset)` (`0x29c508` mainnet / `0x2988` minimal) within 64-bit address space.
- The `builders` `PartRef` at `state + buildersOffset(preset)` satisfies `buildersPartOffset % 8 == 0`, `beaconStateMinBytes(preset) <= buildersPartOffset`, and `state + buildersPartOffset` fits `96 * buildersCount` bytes.
- `builder_index` is 8-byte aligned and fits 8 bytes; `out` is 8-byte aligned and fits 8 bytes.
- `out` (8 bytes) is pairwise disjoint (`Apart`) from `state` (`beaconStateMinBytes`), the `builders` table (`96 * buildersCount`), and `builder_index` (8 bytes).
- Core ISA ABI preconditions hold (valid/even return address, callee-saved registers, stack bound, and loaded readable code image).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.
- Step bound (`stepBound`): 16 on x86-64, 25 on ARM64, 27 on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_is_active_builder` in the object of gloas, with `_` before it on macOS; `lantern_is_active_builder` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `builder_index`, `out`.

### Reference

- `lean/Reference/LanternReference/IsActiveBuilder.lean` (`Lantern.Reference.IsActiveBuilder.spec`, backed by `EthLib.Consensus.isActiveBuilder` from `ImportedEthLib` / `EthLib.Consensus.Builders.isActiveBuilder`).

### Proofs

- `lean/Proofs/LanternProofs/X86_64/lantern_is_active_builder/Equal.lean` (`Lantern.X86_64.lantern_is_active_builder.equal`, `publicTrace`, `nonVacuity`)
- `lean/Proofs/LanternProofs/ARM64/lantern_is_active_builder/Equal.lean` (`Lantern.ARM64.lantern_is_active_builder.equal`, `publicTrace`, `nonVacuity`)
- `lean/Proofs/LanternProofs/RISCV64/lantern_is_active_builder/Equal.lean` (`Lantern.RISCV64.lantern_is_active_builder.equal`, `publicTrace`, `nonVacuity`)

## Function `lantern_get_pending_balance_to_withdraw_for_builder`

Sums a builder's pending withdrawals and payments in Gloas.

### Signature

```
lantern_get_pending_balance_to_withdraw_for_builder(state, builder_index, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | Gloas `BeaconState` |
| `builder_index` | input | u64 |
| `out` | output | u64 Gwei |

### Returns

- `LANTERN_OK` (`0`). `out` holds the sum of the matching amounts.
- `LANTERN_INVALID_OVERFLOW` (`4`). The running sum exceeds `2^64 - 1`.

### Caller must

- Borrow a well-formed Gloas `BeaconState` in the active preset, with a readable extent established independently of the embedded size. The complete fixed prefix is `0x2fd740` bytes on mainnet and `0x3948` bytes on minimal.
- Keep each part after the fixed prefix and within the logical state size and the granted extent. The proof uses the aligned withdrawal PartRef offset and the bound `offset + 40 * count ≤ stateBytes` for that part.
- Provide an eight-byte readable `builder_index` and an eight-byte writable `out`. All three pointers are eight-byte aligned, and their complete accessible ranges fit without address wraparound.
- Keep `out` disjoint from the complete state allocation, including its unused capacity, and from `builder_index`, executable text, constants, and stack. The two input ranges may overlap each other.
- Supply the core ABI entry, an executable loaded image, and a valid return context. Keep state and argument bytes stable during the borrow. Concurrent calls may share read-only input ranges and use separate writable ranges and call stacks.
- Treat the preset, argument addresses, withdrawal offset and count, queried builder index, and the examined builder indices and amounts as public when preparing the call and disclosing its timing, status, and result. The function does not inspect the remaining state bytes or prior output.

### Function does

- Visits the 40-byte entries in `builder_pending_withdrawals`, then the 56-byte entries in `builder_pending_payments`. The payment vector has 64 entries on mainnet and 16 on minimal.
- Adds each matching amount with checked unsigned 64-bit arithmetic. It writes one little-endian u64 on success.

### Function never

- Calls another function or the operating system, or retains borrowed pointers.

### Effects

- Preserves the complete state and builder-index buffers on every return. Overflow leaves all eight output bytes unchanged.

### Limits

- Stack is eight bytes on x86-64, including the return address, and zero on ARM64 and RV64.
- For `n` withdrawals and `p` payments, the instruction bounds are `12 + 9*n + 7*p` on x86-64 and `19 + 10*n + 9*p` on RV64. On ARM64 they are `17 + 10*n + 9*p` on mainnet and `12 + 10*n + 9*p` on minimal.

### ABI

- Role: L1.
- Symbol: `lantern_gloas_get_pending_balance_to_withdraw_for_builder` in the linked library, with the Mach-O leading underscore.
- Convention: core ABI. Each argument is passed by pointer and status is returned as a u64.
- Argument order: `state`, `builder_index`, `out`. The state extent is caller-established proof metadata.

### Reference

- The pinned [EthLib accessor](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Builders.lean#L106) defines the sum and overflow outcome.
- The [Lean reference and complete-extent contract](../../lean/Reference/LanternReference/GetPendingBalanceToWithdrawForBuilder.lean) prove the byte adapter agrees with EthLib for both presets.

### Proofs

- `x86_64`. Equal, public trace, and non-vacuity for loaded SysV instructions, with the modeled noninteger registers and MXCSR preserved. [Statement](../../tests/runner/lean/Registered/X86_64/lantern_get_pending_balance_to_withdraw_for_builder/Statement.lean).
- `arm64`. Equal, public trace, and non-vacuity for loaded AAPCS64 instructions, with all modeled vector registers and FPSR preserved. [Statement](../../tests/runner/lean/Registered/ARM64/lantern_get_pending_balance_to_withdraw_for_builder/Statement.lean).
- `riscv64`. Equal, public trace, and non-vacuity for real RV64 Sail retirement in its ordinary RAM scalar profile. The register-file frame includes every modeled FPR and FCSR. [Statement](../../tests/runner/lean/Registered/RISCV64/lantern_get_pending_balance_to_withdraw_for_builder/Statement.lean).
- The two-run proofs compare every executed instruction address, data-access addresses, instruction counts, calls, and effects while leaving unread input bytes arbitrary. Direct ABI vectors exercise ARM64 FPCR, x86-64 x87 control, and the RISC-V LP64D floating state with floating point enabled.

## Function `lantern_can_builder_cover_bid`

Whether a builder's balance, less MIN_DEPOSIT_AMOUNT and its pending withdrawals, covers a bid.

### Signature

```
lantern_can_builder_cover_bid(state, builder_index, bid_amount, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `builder_index` | input | u64 |
| `bid_amount` | input | u64: Gwei |
| `out` | output | u64: 1 or 0 |

### Returns

- `LANTERN_OK`: `out` holds 1 or 0.
- `LANTERN_INVALID_VALIDATOR_INDEX`: `builder_index` names no builder. `out` holds 0.
- `LANTERN_INVALID_OVERFLOW`: pending withdrawals and payments, or their sum with `MIN_DEPOSIT_AMOUNT`, exceed `2^64 - 1`. `out` holds 0.

### Caller must

- Pass a valid, 8-byte-aligned Gloas `BeaconState` with its complete allocated extent readable. Its size header and each `PartRef` must fit the extent. In memory, the builder entries fit between the builders and pending-withdrawals offsets, and the withdrawal entries fit before the latest execution payload bid.
- Pass two readable, 8-byte-aligned u64 inputs and a writable, 8-byte-aligned u64 output. Keep the output disjoint from both input words and the entire state extent.
- Supply the core ABI stack and return state. Keep the stack separate from the input, output, and linked executable regions.

### Function does

- Clear `out` and check the unsigned builder index against the builder count.
- Read the selected builder's pending withdrawals and payments through `lantern_get_pending_balance_to_withdraw_for_builder`. Check the sum with `MIN_DEPOSIT_AMOUNT` for overflow.
- Return whether the builder's balance covers that sum and the bid. An insufficient balance yields `LANTERN_OK` with `out` equal to 0.

### Function never

- Modifies the state or either input word, including on an error.
- Makes an OS call or keeps a pointer after it returns.

### Limits

- Own stack use is 112 bytes on each ISA, including the incoming return address on x86-64. The total along the call chain is 120 bytes on x86-64 and 112 bytes on ARM64 and RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_can_builder_cover_bid` in the object of gloas, with `_` before it on macOS; `lantern_can_builder_cover_bid` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `builder_index`, `bid_amount`, `out`.

### Reference

- The reference is [EthLib `canBuilderCoverBid`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Builders.lean#L117) at `1db5572e8a2fe0b0404741f619511cb9f2a496ef`. The [Lean contract](../../lean/Reference/LanternReference/CanBuilderCoverBid.lean) checks status, output, and preservation across the full caller-owned state extent.

### Proofs

- The [x86-64 `equal` statement](../../tests/runner/lean/Registered/X86_64/lantern_can_builder_cover_bid/Statement.lean), [ARM64 `equal` statement](../../tests/runner/lean/Registered/ARM64/lantern_can_builder_cover_bid/Statement.lean), and [RISC-V `equal` statement](../../tests/runner/lean/Registered/RISCV64/lantern_can_builder_cover_bid/Statement.lean) cover both presets under the core ABI. On the call path the pending-balance proof receives the complete readable state grant and a separate aligned stack word for its output.
- The registered control-trace proof compares the exact instruction PCs in the actual linked caller and callee executions, including the matching returns. The public memory inputs are the builder index, builder offset and count, the selected balance, the withdrawal offset and count, and the identifier and amount fields in pending withdrawals and payments. Equal public executable configuration fixes the signed call placement. The bid amount, prior output and unused state bytes can vary where they do not alias a public input. The boolean written on success is the permitted disclosure about the bid. External callers are responsible for keeping their own timing and use of the result within that disclosure policy.
- The return proofs preserve the ABI integer state and the modeled noninteger state. x86-64 preserves XMM, MXCSR, the modeled MMX state including x87 tag and TOP, and FS/GS bases. ARM64 preserves all modeled vector registers and FPSR. RISC-V preserves the modeled system registers, including LP64D `fs0`–`fs11` and FCSR, on the pinned Sail scalar RAM execution. The pinned ARM64 model has no FPCR field. The pinned x86-64 model has no x87 control word or full x87 arithmetic state.
- The [linked artifact checks](../../tests/runner/check_can_builder_cover_bid_link.py) bind the signed direct call and reachable caller and callee instructions in each executable. The [Lean vector source](../../tests/generator/can_builder_cover_bid.lean) and [compiled runner](../../tests/runner/can_builder_cover_bid.sh) exercise both presets. The [scoped runner](../../tests/runner/can_builder_cover_bid_ci.sh) regenerates the vectors and replays the checked statements and linked placements.

## Function `lantern_initiate_builder_exit`

Sets a builder's withdrawable epoch to the current epoch plus MIN_BUILDER_WITHDRAWABILITY_DELAY.

### Function does

- Clears `result` to `LANTERN_VALID` (`0`), then reads `idx = u64(builder_index)` and `builders_count = u64(state + buildersCountOffset(preset))`.
- If `idx >= builders_count`, writes `LANTERN_INVALID_VALIDATOR_INDEX` (`31`) to `result` and returns `LANTERN_OK` (`0`) without modifying `state` or its `builders` table.
- Otherwise computes `builders_part = u64(state + buildersOffset(preset))` and `builder_addr = state + builders_part + idx * 96`, reads `slot = u64(state + 0x30)` (`current_epoch = slot >> log2SlotsPerEpoch(preset)`, where `log2SlotsPerEpoch` is `5` for mainnet and `3` for minimal) and `delay = u64(config + 1312)`, and checks whether `current_epoch + delay >= 2^64`.
- On overflow, writes `LANTERN_INVALID_OVERFLOW` (`4`) to `result` and returns `LANTERN_OK` (`0`) without modifying `state` or its `builders` table.
- Otherwise writes `current_epoch + delay` to `u64(builder_addr + 0x58)` and returns `LANTERN_OK` (`0`) (leaving `result` as `LANTERN_VALID` (`0`)).
- Matches `EthLib.Consensus.Builders.initiateBuilderExit` / `EthLib.Consensus.initiateBuilderExit`.

### Signature

```
lantern_initiate_builder_exit(state, builder_index, config, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `builder_index` | input | u64 |
| `config` | input | [`Config`](helpers.md#type-config) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK` (`0`): `result` is `LANTERN_VALID` (`0`), `LANTERN_INVALID_VALIDATOR_INDEX` (`31`) when `builder_index` names no builder (`idx >= builders_count`), or `LANTERN_INVALID_OVERFLOW` (`4`) when `current_epoch + delay` passes `2^64 - 1`.

### Caller must

- `state` is 8-byte aligned and fits `beaconStateMinBytes(preset)` (`0x29c508` mainnet / `0x2988` minimal) within 64-bit address space.
- The `builders` `PartRef` at `state + buildersOffset(preset)` satisfies `buildersPartOffset % 8 == 0`, `beaconStateMinBytes(preset) <= buildersPartOffset`, and `state + buildersPartOffset` fits `96 * buildersCount` bytes.
- `builder_index` is 8-byte aligned and fits 8 bytes; `config` is 8-byte aligned and fits `CONFIG_SIZE` (`1928`) bytes; `result` is 8-byte aligned and fits 8 bytes.
- `result` (8 bytes) is pairwise disjoint (`Apart`) from `state` (`beaconStateMinBytes`), the `builders` table (`96 * buildersCount`), `builder_index` (8 bytes), and `config` (`1928` bytes); `builder_index` and `config` are also disjoint (`Apart`) from `state` and the `builders` table.
- Core ISA ABI preconditions hold (valid/even return address, callee-saved registers, stack bound, and loaded readable code image).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.
- Step bound (`stepBound`): 14 on x86-64, 23 on ARM64, 25 on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_initiate_builder_exit` in the object of gloas, with `_` before it on macOS; `lantern_initiate_builder_exit` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `builder_index`, `config`, `result`.

### Reference

- `lean/Reference/LanternReference/InitiateBuilderExit.lean` (`Lantern.Reference.InitiateBuilderExit.spec`, backed by `EthLib.Consensus.Builders.initiateBuilderExit` from `ImportedEthLib`).

### Proofs

- `lean/Proofs/LanternProofs/X86_64/lantern_initiate_builder_exit/Equal.lean` (`Lantern.X86_64.lantern_initiate_builder_exit.equal`, `publicTrace`, `nonVacuity`)
- `lean/Proofs/LanternProofs/ARM64/lantern_initiate_builder_exit/Equal.lean` (`Lantern.ARM64.lantern_initiate_builder_exit.equal`, `publicTrace`, `nonVacuity`)
- `lean/Proofs/LanternProofs/RISCV64/lantern_initiate_builder_exit/Equal.lean` (`Lantern.RISCV64.lantern_initiate_builder_exit.equal`, `publicTrace`, `nonVacuity`)

## Function `lantern_settle_builder_payment`

Moves the withdrawal of a pending payment, when its amount is not 0, to the builder pending withdrawals, and empties the payment.

### Signature

```
lantern_settle_builder_payment(state, payment_index) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `payment_index` | input | u64 |

### Returns

- `LANTERN_OK`: done.
- `LANTERN_INVALID_INDEX`: `payment_index` is not below 2 * SLOTS_PER_EPOCH; `state` is unchanged.
- `LANTERN_BUFFER_TOO_SMALL`: state.builder_pending_withdrawals has no room for the append; `state` is unchanged.

### Caller must

- Pass a valid Gloas `BeaconState` and a separate readable eight-byte index. Both pointers must be eight-byte aligned and the ranges must fit the address space.
- The aligned withdrawal list starts at or beyond the fixed state. Its live entries fit before the next list, whose offset is at most the state size. The list may be full.

### Function does

- Rejects an out-of-range index before reading the payment.
- For a nonzero amount, checks the remaining capacity before incrementing the withdrawal count and copying the 40-byte withdrawal to the old end of the list.
- Clears the selected 56-byte payment on success, including when the amount is zero and the list is full.

### Effects

The state and index are public. Only the selected payment and, for a nonzero amount, the withdrawal count and appended entry can change. Both errors preserve every byte. The function has no callees.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V.
- Room: one more entry in state.builder_pending_withdrawals when the payment's amount is not 0.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_settle_builder_payment` in the object of gloas, with `_` before it on macOS; `lantern_settle_builder_payment` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `payment_index`.

### Reference

The [contract](../../lean/Reference/LanternReference/SettleBuilderPayment.lean) and [shared proof](../../lean/Proofs/LanternProofs/SettleBuilderPayment.lean) relate payment clearing, the appended withdrawal and invalid-index rejection to pinned [ETHLIB settleBuilderPayment](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Builders.lean). A separate capacity check handles insufficient room in Lantern's packed state.

### Proofs

- The expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_settle_builder_payment/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_settle_builder_payment/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_settle_builder_payment/Statement.lean) cover both presets.
- The [linked checker](../../tests/runner/check_settle_builder_payment_linked.py) checks each body and the call from `lantern_apply_parent_execution_payload`, including argument setup, target and continuation.
- The [generator](../../tests/generator/settle_builder_payment.py) supplies 288 cases to the [ETHLIB runner](../../tests/runner/settle_builder_payment_reference.sh) and the [binary harness](../../tests/runner/settle_builder_payment.c).

### Performance

The leaf implementation checks capacity in place and copies the withdrawal directly. On Linux x86-64 mainnet Gloas, ten alternating pairs of one million calls after warmup on AMD EPYC 4345P core 12 gave the following nanoseconds per call with `CLOCK_MONOTONIC_RAW`. Each call resets the count and amount as needed.

| Path | Previous median (range) | Leaf median (range) |
|---|---|---|
| Zero amount | 2.206 (2.194–2.209) | 1.142 (1.140–1.153) |
| Append | 6.245 (6.242–6.247) | 1.653 (1.616–1.699) |
| Insufficient room | 2.242 (2.236–2.245) | 1.143 (1.141–1.144) |
| Invalid index | 0.951 (0.949–0.952) | 0.760 (0.757–0.762) |

## Function `lantern_process_execution_payload`

Checks the payload's parent hash, prev_randao, timestamp, blob count and the engine's answer; stores its header.

### Signature

```
lantern_process_execution_payload(state, body, execution_valid, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `body` | input | `BeaconBlockBody` |
| `execution_valid` | input | u64: the bits under Caller must |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, or the first failed check: `LANTERN_INVALID_PAYLOAD_PARENT_HASH`, `LANTERN_INVALID_PAYLOAD_PREV_RANDAO`, `LANTERN_INVALID_PAYLOAD_TIMESTAMP`, `LANTERN_INVALID_BLOB_COUNT`, or `LANTERN_INVALID_PAYLOAD` when bit 0 of `execution_valid` is 0.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.
- `execution_valid`: bit 0 is the execution engine's answer to the payload, 1 valid and 0 not. Bit 1 is for block production only (beacon-api.md, produceBlockV3 with `skip_randao_verification`): no check of the RANDAO reveal's signature, and the reveal is mixed in as process_randao does.

### Function does

- Bellatrix: checks the parent hash only when lantern_is_merge_transition_complete.
- Deneb and later: checks the blob count against MAX_BLOBS_PER_BLOCK in deneb, MAX_BLOBS_PER_BLOCK_ELECTRA in electra, and lantern_get_blob_parameters(epoch) from fulu on.
- The header has withdrawals_root from capella on, and blob_gas_used and excess_blob_gas from deneb on.
- Checks the scratch and the room of `state` before any change to `state`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 160 bytes on ARM64, 160 bytes on RISC-V.
- Scratch: S(0).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_execution_payload` in the object of bellatrix to fulu, with `_` before it on macOS; `lantern_process_execution_payload` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `body`, `execution_valid`, `config`, `scratch`, `result`.

## Function `lantern_is_merge_transition_complete`

Whether the state's latest execution payload header differs from the empty header.

### Signature

```
lantern_is_merge_transition_complete(state, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `out` | output | u64: 1 or 0 |

### Returns

- `LANTERN_OK`, always: `out` is 1 when state.latest_execution_payload_header != ExecutionPayloadHeader(), else 0.

### Caller must

- Supply an eight-byte-aligned Bellatrix `BeaconState` and its accessible extent. The extent covers the state size word, the singleton latest-header PartRef, and the complete referenced header. The header's ExtraData PartRef describes an in-range byte list within the header extent.
- Supply a separate eight-byte-aligned writable `out` word. Keep the state and output extents, linked code, and caller stack frame disjoint as required by the ABI.

### Function does

- Resolve the header through the state PartRef. Test its fixed consensus fields and its ExtraData count, then store 1 for a nonempty header or 0 for an empty one.
- Treat the header offset, bytes at header offsets `0x8..0x19b`, `0x1a0..0x1bf`, `0x1c8..0x1cf` and `0x1d0..0x22f` as public. The proof establishes trace independence from every other state byte, including the four padding bytes after `prev_randao`, and from the old output and stack scratch.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Peak stack usage is 136 bytes on x86-64, including the incoming return address and nested call slot, and 128 bytes on ARM64 and RISC-V. The respective retirement bounds are 3,312, 2,754 and 3,298 instructions.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_is_merge_transition_complete` in the object of bellatrix, with `_` before it on macOS; `lantern_is_merge_transition_complete` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `out`.

### Reference

The reference reconstructs the Bellatrix payload header and projects the pinned EthLib `isMergeTransitionComplete` predicate onto it. [Lantern reference](../../lean/Reference/LanternReference/IsMergeTransitionComplete.lean), [pinned EthLib execution transition](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Transition/Execution.lean).

### Proofs

- `equal` proves the exact eight-byte result, success status, output and frame boundaries, ABI restoration, and return. `publicTrace` and `controlTrace` prove equality of public observations and ordered control flow for executions with equal declared public bytes and calling layout. [x86-64 statement](../../tests/runner/lean/Registered/X86_64/lantern_is_merge_transition_complete/Statement.lean), [ARM64 statement](../../tests/runner/lean/Registered/ARM64/lantern_is_merge_transition_complete/Statement.lean), [RISC-V statement](../../tests/runner/lean/Registered/RISCV64/lantern_is_merge_transition_complete/Statement.lean).
- The linked-image check binds all four calls to the verified aligned `lantern_all_zero` pointer ABI and their real return sites. It binds the incoming call from `lantern_process_execution_payload` in each supported executable profile. The RV64 witness uniformly translates the exact ELF addresses into Sail RAM. [Linked-image check](../../tests/runner/check_is_merge_transition_complete_linked.py).

### Test vectors

The direct fixtures exercise every fixed field, the four packed-header padding bytes, relocated header and ExtraData offsets, empty and occupied ExtraData, and allocations with spare capacity. The test harness maps the exact linked wrapper and helper span and checks output, stack use and ABI preservation. [Fixture generator](../../tests/generator/direct/is_merge_transition_complete.py), [mapped harness](../../tests/runner/is_merge_transition_complete.c).

## Function `lantern_is_merge_transition_block`

Identify the first Bellatrix block whose execution payload differs from the empty payload.

### Signature

```
lantern_is_merge_transition_block(state, body, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `body` | input | `BeaconBlockBody` |
| `out` | output | u64: 1 or 0 |

### Returns

- `LANTERN_OK`, always: `out` is 1 or 0.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Each block, body and operation argument is a valid asm-ssz Value of its type.

- Supply readable, non-wrapping state and body ranges and a disjoint writable output word, all 8-byte aligned. The inputs may overlap.
- The latest execution header and payload have aligned singleton parts with at least 560 and 544 bytes respectively. Use the Bellatrix bounds for extra data and transaction counts.

### Function does

- Return success and write 1 exactly when the latest execution header is empty and the body payload is nonempty. Otherwise write 0.
- Compare packed fields and list lengths. Ignore padding, allocation capacity and storage offsets when deciding emptiness.

### Function never

- Writes outside the result word or reads transaction contents.

- Makes an OS call.
- Keeps a pointer after it returns.

### Effects

- The output word is the only change visible to the caller. All input fields and branch decisions are public.

### Limits

- The x86-64 return address occupies 8 bytes. ARM64 and RISC-V use no stack space.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_is_merge_transition_block` in the object of bellatrix, with `_` before it on macOS; `lantern_is_merge_transition_block` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `body`, `out`.

### Reference

[The reference](../../lean/Reference/LanternReference/MergeTransitionBlock.lean) reconstructs the Bellatrix fields and proves agreement with [EthLib `isMergeTransitionBlock`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Transition/Execution.lean) for any represented state and body, including arbitrary transaction lists of the represented length.

### Proofs

- `equal` covers the result, return status, ABI, memory footprint, termination and stack bound. `publicTrace` and `controlTrace` compare observations and instruction paths for equal public inputs. `nonVacuity` supplies a concrete entry and machine witness.
- Expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_is_merge_transition_block/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_is_merge_transition_block/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_is_merge_transition_block/Statement.lean).
- The [linked check](../../tests/runner/check_is_merge_transition_block_linked.py) binds both presets and the incoming call from `lantern_on_block`, including the argument setup and continuation. The leaf has no callees. The RV64 placement shifts linked addresses together into Sail RAM.

### Test vectors

[The generator](../../tests/generator/is_merge_transition_block.py) varies each field, padding, lengths and part placement. [EthLib replay](../../tests/runner/is_merge_transition_block_reference.sh) checks both presets. The [mapped harness](../../tests/runner/is_merge_transition_block.c) checks the output, input preservation and ABI at guard pages.

### Performance

Inlining combines the aligned scans into a shared 50-word loop and fixed field loads. It removes helper calls and stack storage at the cost of duplicating part of the header comparison. On Linux x86-64 mainnet, pinned to logical CPU 12 of an AMD EPYC 4345P, the previous and new linked bodies took 406.1 and 32.1 ns per call for two empty values, 291.3 and 20.4 ns for a nonempty payload, and 109.8 and 9.9 ns for a nonempty header. These are medians of ten alternating pairs of 100,000 calls after one warm-up pair. In each case the slowest new sample beat the fastest old sample. These measurements cover this CPU and workload only.

## Function `lantern_is_execution_enabled`

Decide whether Bellatrix execution is enabled for the block.

### Signature

```
lantern_is_execution_enabled(state, body, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `body` | input | `BeaconBlockBody` |
| `out` | output | u64: 1 or 0 |

### Returns

- `LANTERN_OK`, always: `out` is 1 or 0.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Each block, body and operation argument is a valid asm-ssz Value of its type.

- Supply readable, non-wrapping state and body ranges and a disjoint writable output word, all 8-byte aligned. The inputs may overlap.
- The latest execution header and payload have aligned singleton parts with at least 560 and 544 bytes respectively. Use the Bellatrix bounds for extra data and transaction counts.

### Function does

- Return success and write 1 exactly when either the latest execution header or the body payload is nonempty. Otherwise write 0.
- Compare packed fields and list lengths. Ignore padding, allocation capacity and storage offsets when deciding emptiness.

### Function never

- Writes outside the result word or reads transaction contents.

- Makes an OS call.
- Keeps a pointer after it returns.

### Effects

- The output word is the only change visible to the caller. All input fields and branch decisions are public.

### Limits

- The x86-64 return address occupies 8 bytes. ARM64 and RISC-V use no stack space.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_is_execution_enabled` in the object of bellatrix, with `_` before it on macOS; `lantern_is_execution_enabled` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `body`, `out`.

### Reference

[The reference](../../lean/Reference/LanternReference/ExecutionEnabled.lean) reconstructs the Bellatrix fields and proves agreement with [EthLib `isExecutionEnabled`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Transition/Execution.lean) for any represented state and body, including arbitrary transaction lists of the represented length.

### Proofs

- `equal` covers the result, return status, ABI, memory footprint, termination and stack bound. `publicTrace` and `controlTrace` compare observations and instruction paths for equal public inputs. `nonVacuity` supplies a concrete entry and machine witness.
- Expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_is_execution_enabled/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_is_execution_enabled/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_is_execution_enabled/Statement.lean).
- The [linked check](../../tests/runner/check_is_execution_enabled_linked.py) binds both presets and the incoming calls from `lantern_process_block` and both paths in `lantern_validate_beacon_block_gossip`, including the argument setup and continuation. The leaf has no callees. The RV64 placement shifts linked addresses together into Sail RAM.

### Test vectors

[The generator](../../tests/generator/is_execution_enabled.py) varies each field, padding, lengths and part placement. [EthLib replay](../../tests/runner/is_execution_enabled_reference.sh) checks both presets. The [mapped harness](../../tests/runner/is_execution_enabled.c) checks the output, input preservation and ABI at guard pages.

### Performance

Both Bellatrix predicates share an assembly macro. The enabled variant computes the disjunction in one scan of the header and at most one scan of the payload. It trades a larger leaf body for eliminating the wrapper stack frame, two calls and a redundant header scan. On Linux x86-64 mainnet, pinned to logical CPU 12 of an AMD EPYC 4345P, the previous and new linked implementations took 146.4 and 21.8 ns per call with two empty values, 150.3 and 21.8 ns with a nonempty payload, and 112.3 and 19.8 ns with a nonempty header. Each median covers ten alternating pairs of 100,000 calls after one warm-up pair. Each new sample beat every corresponding baseline sample on this CPU.

## Function `lantern_get_blob_parameters`

The last BLOB_SCHEDULE entry whose epoch is at most epoch, else the electra limit.

### Signature

```
lantern_get_blob_parameters(epoch, config, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `epoch` | input | u64 |
| `config` | input | `Config` |
| `out` | output | `BlobParameters` |

### Returns

- `LANTERN_OK`, always.

### Caller must

- `epoch`, `config`, and `out` are 8-byte aligned and fit within the 64-bit address space, with `out` (16 bytes) disjoint from `epoch` (8 bytes) and `config` (`configSize` bytes).
- The values of `config` are those of [Type Config](helpers.md#type-config): `CONFIG_BLOB_SCHEDULE_COUNT` is at most 32 and entries `0..CONFIG_BLOB_SCHEDULE_COUNT-1` in `CONFIG_BLOB_SCHEDULE` have strictly ascending `EPOCH` values.

### Function does

- Scans `CONFIG_BLOB_SCHEDULE` in reverse and writes to `out` the `(epoch, max_blobs_per_block)` pair of the last entry whose `EPOCH` is at most `epoch`, or `(ELECTRA_FORK_EPOCH, MAX_BLOBS_PER_BLOCK_ELECTRA)` if no entry matches, returning `LANTERN_OK`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_blob_parameters` in the object of fulu to gloas, with `_` before it on macOS; `lantern_get_blob_parameters` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `epoch`, `config`, `out`.

### Reference

- `lean/Reference/LanternReference/GetBlobParameters.lean`: `Lantern.Reference.GetBlobParameters.spec` backed by `ImportedEthLib` (`EthLib.Consensus.Config.getBlobParameters`), with `Lantern.Reference.GetBlobParameters.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

The proofs trace each comparison during the reverse schedule scan. They cover the first matching entry and the Electra fallback, including the empty schedule.

- The [x86-64 statements](../../tests/runner/lean/Registered/X86_64/lantern_get_blob_parameters/Statement.lean) and [proofs](../../lean/Proofs/LanternProofs/X86_64/lantern_get_blob_parameters/Equal.lean) cover `equal`, `publicTrace`, `controlTrace` and `nonVacuity` with a bound of 266 instructions.
- The [ARM64 statements](../../tests/runner/lean/Registered/ARM64/lantern_get_blob_parameters/Statement.lean) and [proofs](../../lean/Proofs/LanternProofs/ARM64/lantern_get_blob_parameters/Equal.lean) cover `equal`, `publicTrace`, `controlTrace` and `nonVacuity` with a bound of 201 instructions.
- The [RISC-V statements](../../tests/runner/lean/Registered/RISCV64/lantern_get_blob_parameters/Statement.lean) and [proofs](../../lean/Proofs/LanternProofs/RISCV64/lantern_get_blob_parameters/Equal.lean) cover `equal`, `publicTrace`, `controlTrace` and `nonVacuity` with a bound of 202 instructions.

## Function `lantern_kzg_commitment_to_versioned_hash`

Replaces the first byte of the 48-byte commitment’s SHA-256 digest with VERSIONED_HASH_VERSION_KZG.

### Signature

```
lantern_kzg_commitment_to_versioned_hash(kzg_commitment, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `kzg_commitment` | input | `KZGCommitment`: 48 bytes |
| `out` | output | Bytes32: the versioned hash |

### Returns

- `LANTERN_OK`, always.

### Caller must

- Pass a readable, non-wrapping 48-byte `KZGCommitment` pointer `kzg_commitment` (`Fits kzg_commitment 48`) and an 8-byte aligned, writable, non-wrapping 32-byte `Bytes32` output pointer `out` (`out % 8 = 0`, `Fits out 32`), byte-disjoint from `kzg_commitment` (`Apart kzg_commitment 48 out 32`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack (`688` bytes on x86-64 including `656` for `lantern_sha256_short`, `592` bytes on ARM64 including `560` for `lantern_sha256_short`, `656` bytes on RISC-V including `624` for `lantern_sha256_short`), readable `kzg_commitment`, and writable `out` regions.

### Function does

- Writes 48 as a little-endian u64 in an aligned private stack slot and passes the address of that slot to `lantern_sha256_short(kzg_commitment, &length, out)`. Replaces byte 0 of the result with `VERSIONED_HASH_VERSION_KZG` (`0x01`), preserves memory outside the stack and output spans, restores callee-saved registers, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 32 bytes on x86-64 (return address included), 32 bytes on ARM64, 32 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_kzg_commitment_to_versioned_hash` in the object of deneb to gloas, with `_` before it on macOS; `lantern_kzg_commitment_to_versioned_hash` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `kzg_commitment`, `out`.

### Reference

- [Pinned ETHLIB `kzgCommitmentToVersionedHash`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Cryptography/Kzg/VersionedHash.lean) and the [Lantern contract and capacity theorem](../../lean/Reference/LanternReference/KzgCommitmentToVersionedHash.lean).

### Proofs

- **x86-64** uses the signed linked CALL displacement and the scalar SHA contract. [Proof](../../lean/Proofs/LanternProofs/X86_64/lantern_kzg_commitment_to_versioned_hash/Equal.lean) · [Registered statements for functional equality, public trace, capacity, and non-vacuity](../../tests/runner/lean/Registered/X86_64/lantern_kzg_commitment_to_versioned_hash/Statement.lean).
- **ARM64** uses the signed linked BL displacement and the scalar SHA contract. [Proof](../../lean/Proofs/LanternProofs/ARM64/lantern_kzg_commitment_to_versioned_hash/Equal.lean) · [Registered statements for functional equality, public trace, capacity, and non-vacuity](../../tests/runner/lean/Registered/ARM64/lantern_kzg_commitment_to_versioned_hash/Statement.lean).
- **RISC-V** uses the unrelaxed AUIPC/JALR pair to reach the preceding SHA wrapper in the pinned Sail model. [Proof](../../lean/Proofs/LanternProofs/RISCV64/lantern_kzg_commitment_to_versioned_hash/Equal.lean) · [Registered statements for functional equality, public trace, capacity, and non-vacuity](../../tests/runner/lean/Registered/RISCV64/lantern_kzg_commitment_to_versioned_hash/Statement.lean).

### Linked executables

- The executable check compares mapped caller and callee instructions on Linux, Windows, and macOS for the supported architectures. It trusts LLVM 23.1.5 `llvm-nm` for symbol extraction and the Python ELF, PE and Mach-O parsers and signed call checks for mapping and byte comparison. The x86-64 proof uses a reviewed byte-to-instruction table. [Executable checker](../../tests/runner/check_kzg_versioned_hash_linked.py).
- The loader must map the checked bytes with the modeled permissions and preserve the linked direct-call bindings. The platform establishes the ISA and feature state. The caller establishes the entry ABI, stack reserve, and owned memory spans. The RISC-V model uses RAM at `[0x80000000, 0x100000000)`.
- Scalar crypto bytes are tied to the pinned model. Executable byte checks and Linux vector tests cover the optional x86-64 and ARM64 LX crypto paths. Machine equivalence for those accelerated implementations is pending at the pinned crypto revision.
- The vector runner exercises all four fork entry points with arbitrary 48-byte commitments at all eight input byte alignments. It can remap and execute unchanged code spans from the verified ELF, PE and Mach-O images inside a matching Linux ISA process. The native OS loader is a separate environment boundary. The Lean vector runner evaluates the same vectors through the pinned reference. [Executable vectors](../../tests/runner/check_kzg_versioned_hash_vectors.py) · [Lean vectors](../../tests/runner/lean/KzgVersionedHashVectors.lean).

## Function `lantern_compute_time_at_slot`

The start of slot in seconds: (genesis_time in ms, saturated, + slot * SLOT_DURATION_MS) // 1000.

### Signature

```
lantern_compute_time_at_slot(genesis_time, slot, config, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `genesis_time` | input | u64: seconds |
| `slot` | input | u64 |
| `config` | input | [`Config`](helpers.md#type-config) |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`: `out` holds the time.
- `LANTERN_INVALID_OVERFLOW`: the time in ms leaves the Uint64 range.

### Caller must

- Supported fork: `phase0` through `gloas` (`mainnet` and `minimal` presets).
- `genesis_time` is an 8-byte aligned pointer to a `u64` (`genesis_time % 8 == 0`, `Fits genesis_time 8`).
- `slot` is an 8-byte aligned pointer to a `u64` (`slot % 8 == 0`, `Fits slot 8`).
- `config` is an 8-byte aligned pointer to a [`Config`](helpers.md#type-config) (`config % 8 == 0`, `Fits config 1928`) with `SLOT_DURATION_MS` at offset `120`.
- `out` is an 8-byte aligned pointer to a writable `u64` (`out % 8 == 0`, `Fits out 8`), byte-disjoint from `genesis_time`, `slot`, and `config`.
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with stack/return alignment and disjoint code, stack, and writable `out` regions.

### Function does

- Reads `genesis_time` (`u64`), `slot` (`u64`), and `config.SLOT_DURATION_MS` at `config + 120` (`u64`).
- Saturates `genesis_time * 1000` to `2^64 - 1` (`EthLib.Consensus.Time.secondsToMilliseconds`).
- Checks `slot * config.SLOT_DURATION_MS < 2^64` and `genesis_time_ms + slot * config.SLOT_DURATION_MS < 2^64`; if either overflows `u64`, leaves `out` unchanged and returns `LANTERN_INVALID_OVERFLOW` (`4`).
- Otherwise writes `(genesis_time_ms + slot * config.SLOT_DURATION_MS) / 1000` as an 8-byte little-endian `u64` to `out` (matching `EthLib.Consensus.Time.computeTimeAtSlot`) and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_compute_time_at_slot` in the object of every fork, with `_` before it on macOS; `lantern_compute_time_at_slot` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `genesis_time`, `slot`, `config`, `out`.

### Reference

- `lean/Reference/LanternReference/ComputeTimeAtSlot.lean`: `Lantern.Reference.ComputeTimeAtSlot.spec` backed by `ImportedEthLib` (`EthLib.Consensus.Time.computeTimeAtSlot`, `CONFIG_SLOT_DURATION_MS = 120`, `CONFIG_SIZE = 1928`), with `Lantern.Reference.ComputeTimeAtSlot.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_compute_time_at_slot.Equal`): `Lantern.X86_64.lantern_compute_time_at_slot.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 19`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_compute_time_at_slot.Equal`): `Lantern.ARM64.lantern_compute_time_at_slot.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 18`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_compute_time_at_slot.Equal`): `Lantern.RISCV64.lantern_compute_time_at_slot.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 17`, `stackBound = 0`).

## Function `lantern_verify_execution_payload_bid_signature`

bls.Verify of the builder's key, the signing root of the bid in the DOMAIN_BEACON_BUILDER domain, and the bid's signature.

### Signature

```
lantern_verify_execution_payload_bid_signature(state, signed_bid, config, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `signed_bid` | input | `SignedExecutionPayloadBid` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | u64: 1 or 0 |

### Returns

- `LANTERN_OK`: `out` holds 1 for a valid signature, else 0.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.
- `LANTERN_INVALID_VALIDATOR_INDEX`: the bid's builder index names no builder.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Takes the domain of the current epoch (get_domain).
- Verifies with `crypto_bls_verify` of asm-crypto.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 208 bytes on x86-64 (return address included), 208 bytes on ARM64, 208 bytes on RISC-V.
- Scratch: S(0).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_verify_execution_payload_bid_signature` in the object of gloas, with `_` before it on macOS; `lantern_verify_execution_payload_bid_signature` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `signed_bid`, `config`, `scratch`, `out`.

## Function `lantern_verify_execution_payload_envelope_signature`

bls.Verify of the signer's key, the signing root of the envelope in the DOMAIN_BEACON_BUILDER domain, and the envelope's signature.

### Signature

```
lantern_verify_execution_payload_envelope_signature(state, signed_envelope, config, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `signed_envelope` | input | `SignedExecutionPayloadEnvelope` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | u64: 1 or 0 |

### Returns

- `LANTERN_OK`: `out` holds 1 for a valid signature, else 0.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.
- `LANTERN_INVALID_VALIDATOR_INDEX`: the signer is not in the state.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- The signer: for `builder_index` BUILDER_INDEX_SELF_BUILD, the validator of `state.latest_block_header.proposer_index`; else the builder at `builder_index`.
- Takes the domain of the current epoch (get_domain).
- Verifies with `crypto_bls_verify` of asm-crypto.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 208 bytes on x86-64 (return address included), 208 bytes on ARM64, 208 bytes on RISC-V.
- Scratch: S(0).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_verify_execution_payload_envelope_signature` in the object of gloas, with `_` before it on macOS; `lantern_verify_execution_payload_envelope_signature` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `signed_envelope`, `config`, `scratch`, `out`.

## Function `lantern_process_execution_payload_bid`

Checks the block's execution payload bid, records its pending payment, and stores it as state.latest_execution_payload_bid.

### Signature

```
lantern_process_execution_payload_bid(state, signed_bid, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `signed_bid` | input | `SignedExecutionPayloadBid` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, `LANTERN_INVALID_PAYLOAD_BID` for a failed check, or the failed check of a callee.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short, or state.latest_execution_payload_bid has no room for the bid.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) whose parts have the room named under Limits.
- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- A self build (builder index BUILDER_INDEX_SELF_BUILD): a value of 0 and the G2 point at infinity as signature.
- Another builder: lantern_is_active_builder, version PAYLOAD_BUILDER_VERSION, lantern_can_builder_cover_bid and lantern_verify_execution_payload_bid_signature.
- Then the commitments within the epoch's blob limit, the bid's slot the state's slot above GENESIS_SLOT, its parent block hash state.latest_block_hash and not its block hash, its parent block root the root at the slot before, and its prev_randao the current epoch's mix.
- A value above 0: the BuilderPendingPayment of weight 0 and the proposer of the slot at builder_pending_payments[SLOTS_PER_EPOCH + slot % SLOTS_PER_EPOCH].
- Checks the scratch and the room of `state` before any change to `state`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 176 bytes on x86-64 (return address included), 176 bytes on ARM64, 176 bytes on RISC-V.
- Scratch: S(0).
- Room: the bytes of the bid in state.latest_execution_payload_bid; a copy gives BID_ROOM (state.md).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_execution_payload_bid` in the object of gloas, with `_` before it on macOS; `lantern_process_execution_payload_bid` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `signed_bid`, `config`, `scratch`, `result`.

## Function `lantern_process_parent_execution_payload`

When the bid builds on the parent's payload, checks the parent's execution requests against the parent bid and applies them; else checks that there are none.

### Signature

```
lantern_process_parent_execution_payload(state, block, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `block` | input | `BeaconBlock` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, `LANTERN_INVALID_PARENT_REQUESTS` for requests that do not match, or the failed check of a callee.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short, or the state lacks the room of lantern_apply_parent_execution_payload.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) whose parts have the room named under Limits.
- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- The parent was full when the bid's parent block hash is the block hash of state.latest_execution_payload_bid: hash_tree_root of block.body.parent_execution_requests must be the parent bid's execution_requests_root, then lantern_apply_parent_execution_payload.
- Else every list of the requests must be empty.
- Checks the scratch and the room of `state` before any change to `state`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 128 bytes on x86-64 (return address included), 128 bytes on ARM64, 128 bytes on RISC-V.
- Scratch: S(1).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_parent_execution_payload` in the object of gloas, with `_` before it on macOS; `lantern_process_parent_execution_payload` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `block`, `config`, `scratch`, `result`.

## Function `lantern_apply_parent_execution_payload`

Settles the parent's builder payment, applies the parent's execution requests, marks the parent's payload available and takes its block hash.

### Signature

```
lantern_apply_parent_execution_payload(state, requests, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `requests` | input | `ExecutionRequests` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, `LANTERN_INVALID_PARENT_REQUESTS` when a list is above its MAX_*_REQUESTS_PER_PAYLOAD, or the failed check of a callee.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short, or the state lacks the room of lantern_parent_room.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) whose parts have the room named under Limits.
- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Copies each packed 116-byte consolidation request into an eight-byte aligned stack slot before calling `lantern_process_consolidation_request`.
- A parent in the current epoch: lantern_settle_builder_payment of SLOTS_PER_EPOCH + parent_slot % SLOTS_PER_EPOCH; in the previous epoch: of parent_slot % SLOTS_PER_EPOCH; older, with a bid value above 0: appends the bid's BuilderPendingWithdrawal.
- Then the deposit, withdrawal, consolidation, builder deposit and builder exit requests, in that order, at the state's slot.
- Then execution_payload_availability[parent_slot % SLOTS_PER_HISTORICAL_ROOT] = 1 and latest_block_hash = the parent bid's block hash.
- Checks the scratch and the room of `state` before any change to `state`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 288 bytes on x86-64 (return address included), 288 bytes on ARM64, 288 bytes on RISC-V.
- Scratch: S(1).
- Room: as lantern_parent_room.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_apply_parent_execution_payload` in the object of gloas, with `_` before it on macOS; `lantern_apply_parent_execution_payload` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `requests`, `config`, `scratch`, `result`.

## Function `lantern_process_randao`

Checks the proposer's RANDAO reveal of the epoch and mixes its hash into the epoch's mix.

### Signature

```
lantern_process_randao(state, body, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `body` | input | `BeaconBlockBody` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, or `LANTERN_INVALID_VALIDATOR_INDEX` or `LANTERN_INVALID_RANDAO_REVEAL`.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Checks the scratch and the room of `state` before any change to `state`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.
- Scratch: S(0).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_randao` in the object of every fork, with `_` before it on macOS; `lantern_process_randao` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `body`, `config`, `scratch`, `result`.

## Function `lantern_process_eth1_data`

Appends the body's eth1 vote and adopts it when more than half the period voted for it.

### Signature

```
lantern_process_eth1_data(state, body, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `body` | input | `BeaconBlockBody` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK` after appending a vote and writing zero to the result.
- `LANTERN_BUFFER_TOO_SMALL` if scratch has less than 1 MiB, the voting period is full, or the packed votes have fewer than 72 bytes free. State and result are unchanged.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

Checks the scratch header, the voting period limit (32 votes on minimal or 2,048 on mainnet), and the space before the validators. Counts the new vote once and compares its nine words against each previous vote. Appends the vote and increments the count. Replaces the selected Eth1 data only when the tally exceeds half the period.

### Effects

The inputs are public. Only the vote count, new vote, selected Eth1 data on a majority, and the result word can change. The function has no callees.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_eth1_data` in the object of every fork, with `_` before it on macOS; `lantern_process_eth1_data` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `body`, `config`, `scratch`, `result`.

### Reference

The [contract](../../lean/Reference/LanternReference/ProcessEth1Data.lean) and [shared proof](../../lean/Proofs/LanternProofs/ProcessEth1Data.lean) relate the vote list and selected value to pinned [ETHLIB processEth1Data](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Transition/Block.lean). The proof also covers ETHLIB's full-period rejection and rollback on storage errors.

### Proofs

- The expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_process_eth1_data/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_process_eth1_data/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_process_eth1_data/Statement.lean) cover both presets and all eight forks.
- The [linked checker](../../tests/runner/check_process_eth1_data_linked.py) checks each body and the call from `lantern_process_block`, including argument setup, target and continuation.
- The [generator](../../tests/generator/process_eth1_data.py) supplies 186 cases to the [ETHLIB runner](../../tests/runner/process_eth1_data_reference.sh) and [binary harness](../../tests/runner/process_eth1_data.c).

### Performance

On Linux x86-64 mainnet Gloas, ten alternating pairs after warmup on AMD EPYC 4345P core 12 gave the following nanoseconds per call using `CLOCK_MONOTONIC_RAW`. Each call resets the count. All previous votes match.

| Previous votes | Calls per sample | Previous median (range) | Leaf median (range) |
|---|---|---|---|
| 0 | 1,000,000 | 4.937 (4.931–4.945) | 1.461 (1.455–1.517) |
| 32 | 50,000 | 49.525 (49.351–59.669) | 31.984 (31.900–32.047) |
| 1,024 | 2,000 | 1,373.403 (1,254.859–1,625.313) | 1,020.976 (1,018.797–1,022.344) |

## Function `lantern_process_operations`

Checks that the body holds no deposits, then applies each list of operations in spec order.

### Signature

```
lantern_process_operations(state, body, config, scratch, result) -> status                (phase0 to fulu)
lantern_process_operations(state, body, parent_slot, config, scratch, result) -> status   (gloas)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `body` | input | `BeaconBlockBody` |
| `parent_slot` | input | u64: the slot of the parent block; gloas only |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, `LANTERN_INVALID_DEPOSITS` when the body's deposit count is not the expected one, `LANTERN_INVALID_OVERFLOW`, `LANTERN_INVALID_OPERATIONS` when a gloas body holds more operations of a kind than its MAX_*, or the first failed check of an operation.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch`, or the room an operation needs in `state`, is short.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- In Electra and Fulu, copies each packed 116-byte consolidation request into an eight-byte aligned stack slot before calling `lantern_process_consolidation_request`.
- Phase0 to deneb: asserts len(body.deposits) == min(MAX_DEPOSITS, eth1_data.deposit_count - eth1_deposit_index).
- Electra: with limit = min(eth1_data.deposit_count, deposit_requests_start_index), asserts len(body.deposits) == min(MAX_DEPOSITS, limit - eth1_deposit_index) while eth1_deposit_index < limit, else len(body.deposits) == 0.
- Phase0 to electra: applies the deposits after the attestations.
- Fulu and gloas: asserts that the body holds no deposits.
- Capella and later: also the BLS to execution changes; electra and fulu: also the execution requests.
- Gloas: asserts each list within its MAX_* (the bodies' lists are progressive), then the proposer slashings, attester slashings, attestations with `parent_slot`, voluntary exits, BLS to execution changes and payload attestations. The execution requests are the parent's, applied by lantern_process_parent_execution_payload.
- Altair and later: get_base_reward_per_increment once for all the attestations of the body. The first attestation that reaches it computes it; the others take that value. No operation of a block changes an effective balance or an active validator of the current epoch, so the value holds for every attestation.
- Checks the scratch and the room of `state` before any change to `state`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own on all three ISAs is 224 bytes for Electra and Fulu and 112 bytes for the other forks. These sizes include the return address on x86-64.
- Scratch: S(10).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_operations` in the object of every fork, with `_` before it on macOS; `lantern_process_operations` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `body`, `config`, `scratch`, `result`; gloas: `state`, `body`, `parent_slot`, `config`, `scratch`, `result`.

## Function `lantern_process_deposit`

Checks the deposit's Merkle proof against eth1_data.deposit_root at eth1_deposit_index, steps the index and applies the deposit.

### Signature

```
lantern_process_deposit(state, deposit, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `deposit` | input | `Deposit` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, `LANTERN_INVALID_DEPOSIT` when the proof fails, or `LANTERN_INVALID_OVERFLOW`.
- `LANTERN_BUFFER_TOO_SMALL`: the validator lists have no room for a new validator, or `scratch` is short. The state is unchanged.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Checks the room before any change.
- Checks the scratch and the room of `state` before any change to `state`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 224 bytes on x86-64 (return address included), 224 bytes on ARM64, 224 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_deposit` in the object of phase0 to electra, with `_` before it on macOS; `lantern_process_deposit` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `deposit`, `config`, `scratch`, `result`.

## Function `lantern_apply_deposit`

Adds a validator for a new public key when its deposit signature is valid, or increases the balance of the validator with the key.

### Signature

```
lantern_apply_deposit(state, data, config, scratch) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `data` | input | `DepositData`: pubkey, withdrawal_credentials, amount and signature |
| `config` | input | `Config` |
| `scratch` | scratch | `Scratch` |

### Returns

- `LANTERN_OK`: the deposit is applied, or skipped for an invalid signature.
- `LANTERN_BUFFER_TOO_SMALL`: a new validator has no room in the validator lists. The state is unchanged.
- Electra: `LANTERN_BUFFER_TOO_SMALL` also when pending_deposits has no room for one more entry. The state is unchanged.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Phase0 to deneb: a new validator gets the deposit's amount; the validator of a known key gets its balance increased.
- Electra: a new validator starts with balance 0, and the deposit, for a known key too, goes to state.pending_deposits with slot GENESIS_SLOT.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 384 bytes on x86-64 (return address included), 384 bytes on ARM64, 384 bytes on RISC-V. This maximum applies to Electra. Earlier forks use 224 bytes on each ISA.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_apply_deposit` in the object of phase0 to electra, with `_` before it on macOS; `lantern_apply_deposit` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `data`, `config`, `scratch`.

## Function `lantern_process_proposer_slashing`

Checks two different signed headers of one proposer and slot, then slashes the proposer.

### Signature

```
lantern_process_proposer_slashing(state, proposer_slashing, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `proposer_slashing` | input | `ProposerSlashing` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, `LANTERN_INVALID_PROPOSER_SLASHING`, `LANTERN_INVALID_VALIDATOR_INDEX`, or the first failed check of lantern_slash_validator.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Checks the scratch and the room of `state` before any change to `state`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 224 bytes on x86-64 (return address included), 224 bytes on ARM64, 224 bytes on RISC-V.
- Scratch: S(1).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_proposer_slashing` in the object of every fork, with `_` before it on macOS; `lantern_process_proposer_slashing` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `proposer_slashing`, `config`, `scratch`, `result`.

## Function `lantern_process_attester_slashing`

Checks two conflicting valid indexed attestations, then slashes each slashable validator in both.

### Signature

```
lantern_process_attester_slashing(state, attester_slashing, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `attester_slashing` | input | `AttesterSlashing` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, `LANTERN_INVALID_ATTESTER_SLASHING`, or the first failed check of lantern_slash_validator.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Checks the scratch and the room of `state` before any change to `state`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 144 bytes on ARM64, 144 bytes on RISC-V.
- Scratch: S(8).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_attester_slashing` in the object of every fork, with `_` before it on macOS; `lantern_process_attester_slashing` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `attester_slashing`, `config`, `scratch`, `result`.

## Function `lantern_process_attestation`

Checks the attestation's epochs, delay, committees and signature, sets the flags it earns, and pays the proposer.

### Signature

```
lantern_process_attestation(state, attestation, config, scratch, result) -> status                (phase0 to fulu)
lantern_process_attestation(state, attestation, parent_slot, config, scratch, result) -> status   (gloas)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `attestation` | input | `Attestation` |
| `parent_slot` | input | u64: the slot of the parent block; gloas only |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, `LANTERN_INVALID_ATTESTATION`, `LANTERN_INVALID_OVERFLOW`, or the first failed check of the functions it calls.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Phase0: checks the attestation, including data.slot + SLOTS_PER_EPOCH >= state.slot and the source against the justified checkpoint of its epoch, then appends a PendingAttestation to the list of its target epoch.
- Phase0: makes every check, the signature included, and the room check before it changes the state.
- Altair to deneb: asserts data.index < get_committee_count_per_slot, and len(aggregation_bits) == len(committee) for the committee of data.index.
- Altair to capella: also asserts state.slot <= data.slot + SLOTS_PER_EPOCH.
- Electra and fulu: asserts data.index == 0, and takes the committees of committee_bits, each with an attester.
- Gloas: asserts data.index < 2 (the payload status), with the committees as electra. The flags take `parent_slot` (lantern_get_attestation_participation_flag_indices).
- Gloas: an attester with no flags before that gets a new flag adds its effective balance to the weight of the builder pending payment of data.slot (index SLOTS_PER_EPOCH + data.slot % SLOTS_PER_EPOCH for a current epoch target, else data.slot % SLOTS_PER_EPOCH), when lantern_is_attestation_same_slot and the payment's amount is above 0.
- Checks the scratch and the room of `state` before any change to `state`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 144 bytes on ARM64, 160 bytes on RISC-V.
- Scratch: S(10).
- Phase0: room for one PendingAttestation in the list of the target epoch.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_attestation` in the object of every fork, with `_` before it on macOS; `lantern_process_attestation` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `attestation`, `config`, `scratch`, `result`; gloas: `state`, `attestation`, `parent_slot`, `config`, `scratch`, `result`.

## Function `lantern_process_voluntary_exit`

Checks an active, unexited, old enough validator with no pending withdrawals and a valid signature, then starts its exit.

### Signature

```
lantern_process_voluntary_exit(state, signed_voluntary_exit, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `signed_voluntary_exit` | input | `SignedVoluntaryExit` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, `LANTERN_INVALID_VOLUNTARY_EXIT`, `LANTERN_INVALID_VALIDATOR_INDEX` or `LANTERN_INVALID_OVERFLOW`.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Before deneb: the domain is get_domain(state, DOMAIN_VOLUNTARY_EXIT, voluntary_exit.epoch); deneb and later: compute_domain with CAPELLA_FORK_VERSION.
- Electra and later: also asserts get_pending_balance_to_withdraw(state, index) == 0.
- Checks the scratch and the room of `state` before any change to `state`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 224 bytes on x86-64 (return address included), 224 bytes on ARM64, 224 bytes on RISC-V.
- Scratch: S(1).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_voluntary_exit` in the object of every fork, with `_` before it on macOS; `lantern_process_voluntary_exit` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `signed_voluntary_exit`, `config`, `scratch`, `result`.

## Function `lantern_process_bls_to_execution_change`

Checks the BLS credentials and signature, then sets 0x01 credentials with the new address.

### Signature

```
lantern_process_bls_to_execution_change(state, signed_address_change, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `signed_address_change` | input | `SignedBLSToExecutionChange` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID` or `LANTERN_INVALID_BLS_CHANGE`.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Checks the scratch and the room of `state` before any change to `state`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 272 bytes on x86-64 (return address included), 272 bytes on ARM64, 272 bytes on RISC-V.
- Scratch: S(0).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_bls_to_execution_change` in the object of capella to gloas, with `_` before it on macOS; `lantern_process_bls_to_execution_change` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `signed_address_change`, `config`, `scratch`, `result`.

## Function `lantern_process_deposit_request`

Appends a pending deposit of the request at the state's slot.

### Signature

```
lantern_process_deposit_request(state, deposit_request, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `deposit_request` | input | `DepositRequest` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Caller must

- Supply a valid Electra, Fulu or Gloas state with an accurate size header, aligned part offsets, a live pending deposit queue within its physical and type bounds, and an independently established accessible extent.
- Provide a 192-byte request. All five pointers are eight-byte aligned. The state, scratch and eight-byte result are mutually disjoint and separate from the inputs, stack and executable code. All regions fit in the address space.
- Provide a valid scratch header. No scratch payload is needed. Keep inputs stable throughout the call.

### Function does

- Check the list bound and available bytes before writing. Append the first 184 request bytes and the state's slot as a pending deposit, then expose the incremented count on return.
- On Electra only, set `deposit_requests_start_index` to the request index if the old value is `UNSET_DEPOSIT_REQUESTS_START_INDEX`.

### Returns

- `LANTERN_OK` and a zero result word on success.
- `LANTERN_BUFFER_TOO_SMALL` if the list bound or remaining room prevents appending one 192-byte entry. Every byte is unchanged on failure.

### Effects

- The arguments and data are public. Only the result, the count, the appended entry and the conditional index may change.

### Function never

- Makes calls, retains pointers or reads unused queue space.

### Limits

- The stack bound is eight bytes on x86-64 including the return address and zero on ARM64 and RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_deposit_request` in the object of electra to gloas, with `_` before it on macOS; `lantern_process_deposit_request` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `deposit_request`, `config`, `scratch`, `result`.

### Reference

The [Lean reference](../../lean/Reference/LanternReference/ProcessDepositRequest.lean) decodes the request and relates the resulting queue and starting index to [ETHLIB processDepositRequest](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Transition/Operations.lean). The [shared proof](../../lean/Proofs/LanternProofs/ProcessDepositRequest.lean) establishes the capacity decision, preservation of all other bytes and agreement with the typed transition.

### Proofs

- The expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_process_deposit_request/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_process_deposit_request/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_process_deposit_request/Statement.lean) cover both presets from Electra through Gloas.
- The [linked checker](../../tests/runner/check_process_deposit_request_linked.py) checks the body, argument setup, call destination and continuation in `lantern_process_operations` for Electra and Fulu and `lantern_apply_parent_execution_payload` for Gloas.

### Test vectors

[Generated requests](../../tests/generator/process_deposit_request.py) exercise exact fits, shortages, spare capacity, set and unset starting indices, and varying request contents. [ETHLIB replay](../../tests/runner/process_deposit_request_reference.sh) checks the typed transition. The [binary harness](../../tests/runner/process_deposit_request.c) checks the returned status, result, state, guards and ABI.

### Performance

Writing the pending deposit directly removes an intermediate stack copy and the call to `lantern_append_pending_deposit`. For mainnet Electra on Linux x86-64, median times for queues with 0, 1 and 31 live entries fell from 18.72, 18.90 and 18.90 ns to 10.65, 10.63 and 10.57 ns respectively. Each measurement used ten alternating pairs of one million calls after one warm-up pair, pinned to logical CPU 12 on an AMD EPYC 4345P. Each iteration restored the count and starting index, which was unset for the empty queue. The ranges were disjoint in all three cases. These measurements cover only this workload and processor.

## Function `lantern_process_withdrawal_request`

A full exit, or a partial withdrawal of a compounding validator's excess, when the request's checks hold.

### Signature

```
lantern_process_withdrawal_request(state, withdrawal_request, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `withdrawal_request` | input | `WithdrawalRequest` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_BUFFER_TOO_SMALL`: scratch is short, or pending_partial_withdrawals has no room.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Checks the scratch and the room of `state` before any change to `state`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 256 bytes on x86-64 (return address included), 256 bytes on ARM64, 256 bytes on RISC-V.
- Scratch: S(1).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_withdrawal_request` in the object of electra to gloas, with `_` before it on macOS; `lantern_process_withdrawal_request` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `withdrawal_request`, `config`, `scratch`, `result`.

## Function `lantern_process_consolidation_request`

A switch to compounding, or a queued consolidation, when the request's checks hold.

### Signature

```
lantern_process_consolidation_request(state, consolidation_request, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `consolidation_request` | input | `ConsolidationRequest` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_BUFFER_TOO_SMALL`: scratch is short, or pending_deposits or pending_consolidations has no room.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Checks the scratch and the room of `state` before any change to `state`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 224 bytes on x86-64 (return address included), 224 bytes on ARM64, 224 bytes on RISC-V.
- Scratch: S(1).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_consolidation_request` in the object of electra to gloas, with `_` before it on macOS; `lantern_process_consolidation_request` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `consolidation_request`, `config`, `scratch`, `result`.

## Function `lantern_is_valid_switch_to_compounding_request`

Same source and target key of an active, unexited validator with 0x01 credentials of the source address.

### Signature

```
lantern_is_valid_switch_to_compounding_request(state, consolidation_request, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `consolidation_request` | input | `ConsolidationRequest` |
| `out` | output | u64: 1 or 0 |

### Returns

- `LANTERN_OK`, always.

### Caller must

- Supply a valid Electra, Fulu or Gloas state and a readable 116-byte consolidation request. The aligned validator array follows the fixed state and fits within its extent.
- All three pointers are eight-byte aligned and their ranges fit the address space. The writable eight-byte output is disjoint from both inputs.

### Function does

Compares the two 48-byte public keys. For equal keys, scans the validator array in order and stops at the first matching key. Writes one if that validator has the 0x01 prefix, the same 20-byte withdrawal address as the request, an activation epoch at or before the current epoch and an exit epoch of FAR_FUTURE_EPOCH. Writes zero in every other case, including an absent key.

### Effects

Both inputs and the search path are public. Only the eight output bytes change. The function does not read the output and has no callees.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own is eight bytes on x86-64 including the return address and zero on ARM64 and RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_is_valid_switch_to_compounding_request` in the object of electra to gloas, with `_` before it on macOS; `lantern_is_valid_switch_to_compounding_request` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `consolidation_request`, `out`.

### Reference

The [contract](../../lean/Reference/LanternReference/IsValidSwitchToCompoundingRequest.lean) and [shared proof](../../lean/Proofs/LanternProofs/IsValidSwitchToCompoundingRequest.lean) relate the packed request and validator search to the equal-key branch of [ETHLIB processConsolidationRequest](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Transition/Requests.lean), including `findValidatorByPubkey` and `isValidSwitchToCompoundingRequest`.

### Proofs

- The expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_is_valid_switch_to_compounding_request/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_is_valid_switch_to_compounding_request/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_is_valid_switch_to_compounding_request/Statement.lean) cover both presets and all three forks.
- The [linked checker](../../tests/runner/check_is_valid_switch_to_compounding_request_linked.py) checks the body and the call from `lantern_process_consolidation_request`, including argument setup, target and continuation.
- The [generator](../../tests/generator/is_valid_switch_to_compounding_request.py) supplies 1,536 cases to the [ETHLIB runner](../../tests/runner/is_valid_switch_to_compounding_request_reference.sh) and [binary harness](../../tests/runner/is_valid_switch_to_compounding_request.c).

### Performance

The leaf removes four calls and reduces stack use from 192 bytes to eight on x86-64 and zero on ARM64 and RISC-V. The packed-list callers copy 116 bytes per consolidation request for alignment. This benchmark times only the predicate, using the Linux x86-64 mainnet Gloas bodies on AMD EPYC 4345P core 12. The table gives median nanoseconds per call and ranges over ten alternating pairs after warmup using `CLOCK_MONOTONIC_RAW`.

| Path | Calls per sample | Previous | Leaf |
|---|---:|---:|---:|
| Unequal keys | 1,000,000 | 1.137 (1.131–1.150) | 0.946 (0.944–0.948) |
| One validator, valid | 1,000,000 | 4.669 (4.649–4.705) | 2.298 (2.288–2.319) |
| Last of 1,024, valid | 3,000 | 1,081.002 (1,030.943–1,094.459) | 402.714 (312.999–404.253) |
| Missing among 1,024 | 3,000 | 1,084.285 (1,063.130–1,088.528) | 383.438 (306.731–397.995) |

## Function `lantern_switch_to_compounding_validator`

Sets the 0x02 prefix and queues the excess balance.

### Signature

```
lantern_switch_to_compounding_validator(state, index) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `index` | input | u64: a validator index |

### Returns

- `LANTERN_OK` when the credentials are updated and any excess is queued.
- `LANTERN_BUFFER_TOO_SMALL` if pending deposits lack a free slot or 192 bytes of space, even when there is no excess. The state is unchanged.

### Caller must

- Pass a valid Electra, Fulu or Gloas state and a separate readable eight-byte validator index. Both pointers are eight-byte aligned and the ranges fit the address space.
- The index is in range for the equally sized validator and balance lists. The aligned validator, balance and pending deposit lists follow the fixed state in order. Each live list fits before the next part. The pending deposit count respects the fork limit.

### Function does

Checks the fork limit and available space before writing the compounding prefix (0x02) to byte zero of the selected validator's withdrawal credentials. If the balance exceeds MIN_ACTIVATION_BALANCE, sets it to the minimum and appends a pending deposit with the validator's public key, updated credentials, excess amount, infinity signature and GENESIS_SLOT.

### Effects

The state and index are public. Only the prefix byte and, when an excess is queued, the balance, count and new entry can change. The function has no callees.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_switch_to_compounding_validator` in the object of electra to gloas, with `_` before it on macOS; `lantern_switch_to_compounding_validator` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `index`.

### Reference

The [contract](../../lean/Reference/LanternReference/SwitchToCompoundingValidator.lean) and [shared proof](../../lean/Proofs/LanternProofs/SwitchToCompoundingValidator.lean) relate both success paths to pinned [ETHLIB switchToCompoundingValidator](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Mutators.lean) and cover rollback for insufficient packed storage.

### Proofs

- The expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_switch_to_compounding_validator/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_switch_to_compounding_validator/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_switch_to_compounding_validator/Statement.lean) cover both presets and all three forks.
- The [linked checker](../../tests/runner/check_switch_to_compounding_validator_linked.py) checks each body and the call from `lantern_process_consolidation_request`, including argument setup, target and continuation.
- The [generator](../../tests/generator/switch_to_compounding_validator.py) supplies 4,860 cases to the [ETHLIB runner](../../tests/runner/switch_to_compounding_validator_reference.sh) and the [binary harness](../../tests/runner/switch_to_compounding_validator.c).

### Performance

The two leaf functions share the final deposit copy. On Linux x86-64 mainnet Gloas, ten alternating pairs of one million calls after warmup on AMD EPYC 4345P core 12 gave the following nanoseconds per call with `CLOCK_MONOTONIC_RAW`. Each call resets the count and balance.

| Path | Previous median (range) | Leaf median (range) |
|---|---|---|
| No excess | 1.534 (1.517–1.547) | 0.962 (0.954–0.968) |
| Append | 5.220 (5.210–5.311) | 4.537 (4.536–4.539) |
| Insufficient room | 1.331 (1.326–1.333) | 0.951 (0.949–0.952) |

## Function `lantern_queue_excess_active_balance`

Moves a balance above MIN_ACTIVATION_BALANCE to a pending deposit with the infinity signature at GENESIS_SLOT.

### Signature

```
lantern_queue_excess_active_balance(state, index) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `index` | input | u64: a validator index |

### Returns

- `LANTERN_OK` when the balance is at most MIN_ACTIVATION_BALANCE or the excess was queued.
- `LANTERN_BUFFER_TOO_SMALL` when an excess exists and the list lacks a free slot or 192 bytes of space. The state is unchanged.

### Caller must

- Pass a valid Electra, Fulu or Gloas state and a separate readable eight-byte validator index. Both pointers are eight-byte aligned and the ranges fit the address space.
- The index is in range for the equally sized validator and balance lists. The aligned validator, balance and pending deposit lists follow the fixed state in order. Each live list fits before the next part. The pending deposit count respects the fork limit.

### Function does

A balance at or below the threshold leaves all memory unchanged, even if the queue is full. Otherwise the function checks capacity before changing the balance to MIN_ACTIVATION_BALANCE, incrementing the count and appending the validator's key, credentials, excess, infinity signature and GENESIS_SLOT. No other bytes change.

### Effects

The state and index are public. There are no callees.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_queue_excess_active_balance` in the object of electra to gloas, with `_` before it on macOS; `lantern_queue_excess_active_balance` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `index`.

### Reference

The [contract](../../lean/Reference/LanternReference/QueueExcessActiveBalance.lean) and [shared proof](../../lean/Proofs/LanternProofs/QueueExcessActiveBalance.lean) relate both success paths to pinned [ETHLIB queueExcessActiveBalance](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Mutators.lean) and cover rollback for insufficient packed storage.

### Proofs

- The expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_queue_excess_active_balance/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_queue_excess_active_balance/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_queue_excess_active_balance/Statement.lean) cover both presets and all three forks.
- The [linked checker](../../tests/runner/check_queue_excess_active_balance_linked.py) checks each body and the call from `lantern_upgrade_to_electra`, including argument setup, target and continuation.
- The [generator](../../tests/generator/queue_excess_active_balance.py) supplies 4,860 cases to the [ETHLIB runner](../../tests/runner/queue_excess_active_balance_reference.sh) and the [binary harness](../../tests/runner/queue_excess_active_balance.c).

### Performance

The leaf implementation writes directly into the queue. On Linux x86-64 mainnet Gloas, ten alternating pairs of one million calls after warmup on AMD EPYC 4345P core 12 gave the following nanoseconds per call with `CLOCK_MONOTONIC_RAW`. Each call resets the count and balance.

| Path | Previous median (range) | Leaf median (range) |
|---|---|---|
| No excess | 0.970 (0.958–0.978) | 0.760 (0.754–0.762) |
| Append | 15.135 (14.946–15.228) | 2.916 (2.914–2.925) |
| Insufficient room | 1.253 (1.249–1.256) | 1.216 (1.211–1.218) |

## Function `lantern_compute_consolidation_epoch_and_update_churn`

As lantern_compute_exit_epoch_and_update_churn, with the consolidation churn and fields.

### Signature

```
lantern_compute_consolidation_epoch_and_update_churn(state, consolidation_balance, config, scratch, out, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `consolidation_balance` | input | u64: Gwei |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | u64: the epoch |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK` when the function has written a result.
- `LANTERN_BUFFER_TOO_SMALL` when scratch is short. In that case state, out and result are unchanged.

### Caller must

- Pass six eight-byte-aligned pointers. Supply a valid BeaconState, a u64 consolidation balance, a Config with a positive churn quotient for this fork, a Scratch buffer with its byte capacity in the first u64 and separate u64 output and result slots.
- Keep state, scratch, out and result separate from one another and from both inputs.

### Function does

- Use the consolidation churn limit. In Electra and Fulu it is the balance churn limit minus the activation exit churn limit. Gloas uses its own consolidation quotient.
- Start at the later of the recorded earliest consolidation epoch and the activation exit epoch for the current slot. Reset the available balance to the limit when moving to a new starting epoch.
- Advance by the fewest additional epochs needed to cover the consolidation balance. On success, update the two consolidation queue fields, write the epoch to out and write `LANTERN_VALID` to result.
- On arithmetic failure, including a zero rate when additional churn is needed, write `LANTERN_INVALID_OVERFLOW` to result and leave state and out unchanged.

### Function never

- Modifies scratch or either input, makes an OS call or keeps a pointer after returning.

### Limits

- Each ISA uses 64 bytes of its own stack, including the x86-64 return address. Conservative bounds including callees are 408 bytes on x86-64, 352 on ARM64 and 416 on RISC-V.
- Scratch needs 32 + 8n bytes for n validators.
- The state, consolidation balance, configuration and scratch capacity are public.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_compute_consolidation_epoch_and_update_churn` in the object of electra to gloas, with `_` before it on macOS; `lantern_compute_consolidation_epoch_and_update_churn` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `consolidation_balance`, `config`, `scratch`, `out`, `result`.

## Function `lantern_is_valid_builder_deposit_signature`

bls.Verify(pubkey, signing root of the DepositMessage in the builder deposit domain, signature).

### Signature

```
lantern_is_valid_builder_deposit_signature(request, config, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `request` | input | `BuilderDepositRequest`: the layout of a `DepositData` |
| `config` | input | `Config` |
| `scratch` | scratch | `Scratch` |
| `out` | output | Boolean |

### Returns

- `LANTERN_OK`: `out` holds 1 for a valid signature, else 0.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.

### Caller must

- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Takes the domain of DOMAIN_BUILDER_DEPOSIT with GENESIS_FORK_VERSION and a zero root.
- Verifies with `crypto_bls_verify` of asm-crypto.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 224 bytes on x86-64 (return address included), 224 bytes on ARM64, 224 bytes on RISC-V.
- Scratch: S(0).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_is_valid_builder_deposit_signature` in the object of gloas, with `_` before it on macOS; `lantern_is_valid_builder_deposit_signature` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `request`, `config`, `scratch`, `out`.

## Function `lantern_is_pending_validator`

Whether a pending deposit for a pubkey has a valid signature.

### Signature

```
lantern_is_pending_validator(pending_deposits, count, pubkey, config, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `pending_deposits` | input | `PendingDeposit` entries |
| `count` | input | u64: the entries |
| `pubkey` | input | BLSPubkey |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | u64: 1 or 0 |

### Returns

- `LANTERN_OK`: `out` holds 1 when some entry with `pubkey` has a valid signature, else 0.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.

### Caller must

- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- For each entry in order whose pubkey is `pubkey`: lantern_is_valid_deposit_signature; the first valid one gives 1.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.
- Scratch: S(0).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_is_pending_validator` in the object of gloas, with `_` before it on macOS; `lantern_is_pending_validator` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `pending_deposits`, `count`, `pubkey`, `config`, `scratch`, `out`.

## Function `lantern_get_index_for_new_builder`

The first builder that has exited and has a balance of 0, else the builder count.

### Signature

```
lantern_get_index_for_new_builder(state, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`, always.

### Caller must

- Supported fork: `gloas` (`mainnet` and `minimal`).
- `state` is a valid `BeaconState` value (`include/types.inc`) with every PartRef in range, 8-byte aligned (`state % 8 == 0`), fitting in 64-bit address space through `builders` (`Fits state (beaconStateMinBytes preset)`: `0x29c508` mainnet / `0x2988` minimal).
- `state.builders` `PartRef` points to an 8-byte aligned, non-wrapping `Builder` array after the fixed prefix (`buildersPartOffset % 8 == 0`, `beaconStateMinBytes preset <= buildersPartOffset`, `Fits (state + buildersPartOffset) (96 * buildersCount)`).
- `out` is an 8-byte aligned `u64*` pointer (`out % 8 == 0`), fitting 8 bytes in 64-bit address space (`Fits out 8`), and byte-disjoint from `state`'s fixed prefix and `state.builders` array.
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with stack/return alignment and disjoint code, stack, and writable `out` regions.

### Function does

- Reads `state.slot` at `state + 0x30` and derives `current_epoch := slot >>> 5` (mainnet) / `slot >>> 3` (minimal), matching `slot / SLOTS_PER_EPOCH`.
- Reads `state.builders` `PartRef` (`buildersOffset preset`: `0x29c4f8` mainnet / `0x2978` minimal) and `state.builders.count` (`buildersCountOffset preset`: `0x29c500` mainnet / `0x2980` minimal).
- Scans builders `i = 0 .. state.builders.count - 1` in order (`96` bytes per `Builder`, `withdrawable_epoch` at `+0x58`, `balance` at `+0x48`) and selects the first index `i` with `builder.withdrawable_epoch <= current_epoch` and `builder.balance == 0`, or `state.builders.count` if none matches, matching `EthLib.Consensus.getIndexForNewBuilder`.
- Writes that index as an 8-byte little-endian `u64` to `*out`, preserves all memory outside `out`, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_index_for_new_builder` in the object of gloas, with `_` before it on macOS; `lantern_get_index_for_new_builder` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `out`.

### Reference

- `lean/Reference/LanternReference/GetIndexForNewBuilder.lean`: `Lantern.Reference.GetIndexForNewBuilder.spec` backed by `ImportedEthLib` (`EthLib.Consensus.getIndexForNewBuilder`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_get_index_for_new_builder.Equal`): `Lantern.X86_64.lantern_get_index_for_new_builder.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 11 + 9 * buildersCount m a`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_get_index_for_new_builder.Equal`): `Lantern.ARM64.lantern_get_index_for_new_builder.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 15 + 10 * buildersCount m a`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_get_index_for_new_builder.Equal`): `Lantern.RISCV64.lantern_get_index_for_new_builder.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 16 + 8 * buildersCount m a`, `stackBound = 0`).

## Function `lantern_add_builder_to_registry`

Sets or appends a new Builder at lantern_get_index_for_new_builder.

### Signature

```
lantern_add_builder_to_registry(state, pubkey, version, execution_address, amount, slot) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `pubkey` | input | BLSPubkey |
| `version` | input | Uint8 |
| `execution_address` | input | ExecutionAddress |
| `amount` | input | u64: Gwei |
| `slot` | input | u64 |

### Returns

- `LANTERN_OK`: done.
- `LANTERN_BUFFER_TOO_SMALL`: an append has no room; the state is unchanged.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) whose parts have the room named under Limits.
- The five input spans lie outside the writable state. The key, amount and slot have eight-byte alignment. The version and execution address need only byte alignment.

### Function does

- Scan in order for the first builder whose withdrawable epoch has arrived and whose balance is zero. Reuse that entry without changing the count. Otherwise check the gap before builder_pending_withdrawals and increase the count only if a complete entry fits.
- Write the 48-byte key, version byte, 20-byte address and three zero padding bytes. Store the amount as balance, the epoch of the supplied slot as deposit_epoch and FAR_FUTURE_EPOCH as withdrawable_epoch.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), zero on ARM64 and RISC-V.
- Room: one more entry in state.builders when no index is free.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_add_builder_to_registry` in the object of gloas, with `_` before it on macOS; `lantern_add_builder_to_registry` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `pubkey`, `version`, `execution_address`, `amount`, `slot`.

## Function `lantern_process_builder_deposit_request`

Adds a builder for a new key with a valid signature, or credits a known builder.

### Signature

```
lantern_process_builder_deposit_request(state, request, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `request` | input | `BuilderDepositRequest` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, or `LANTERN_INVALID_OVERFLOW` when an epoch or a balance passes 2^64 - 1.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short, or state.builders has no room; the state is unchanged.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) whose parts have the room named under Limits.
- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- For registry insertion, copy the state slot into the local word previously used for the signature verdict.
- Ignores a request whose credentials do not have the BUILDER_WITHDRAWAL_PREFIX.
- A new key: lantern_add_builder_to_registry with PAYLOAD_BUILDER_VERSION and the last 20 credential bytes as address, when lantern_is_valid_builder_deposit_signature passes.
- A known key: a builder that exited and was swept (withdrawable epoch set, balance 0) takes the current epoch plus MIN_BUILDER_WITHDRAWABILITY_DELAY as withdrawable epoch; then its balance takes the amount.
- Checks the scratch and the room of `state` before any change to `state`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 192 bytes on x86-64 (return address included), 192 bytes on ARM64, 192 bytes on RISC-V.
- Scratch: S(0).
- Room: one more entry in state.builders.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_builder_deposit_request` in the object of gloas, with `_` before it on macOS; `lantern_process_builder_deposit_request` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `request`, `config`, `scratch`, `result`.

## Function `lantern_process_builder_exit_request`

Starts the exit of an active builder whose execution address sent the request and who has no pending withdrawals.

### Signature

```
lantern_process_builder_exit_request(state, request, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `request` | input | `BuilderExitRequest` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- Returns `LANTERN_OK` and writes `LANTERN_VALID` to `result` for both ignored and accepted requests. If the pending balance or withdrawal epoch overflows, writes `LANTERN_INVALID_OVERFLOW` and preserves the state.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Each block, body and operation argument is a valid asm-ssz Value of its type.

### Function does

- Ignores a request for an unknown key, an inactive builder, another source address, or a builder with a pending balance to withdraw.
- Uses the first matching public key in registry order. For an eligible builder, sums pending withdrawals and pending payments with overflow checks.
- If the sum is zero, sets the builder’s withdrawable epoch to the current epoch plus `MIN_BUILDER_WITHDRAWABILITY_DELAY`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Uses 8 stack bytes on x86-64 for the return address and no stack space on ARM64 or RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_builder_exit_request` in the object of gloas, with `_` before it on macOS; `lantern_process_builder_exit_request` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `request`, `config`, `scratch`, `result`.

### Reference

The [contract](../../lean/Reference/LanternReference/ProcessBuilderExitRequest.lean) relates the packed state and request to [ETHLIB processBuilderExitRequest](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Transition/BuilderRequests.lean). The [decision proof](../../lean/Proofs/LanternProofs/ProcessBuilderExitRequest/Decision.lean) relates each outcome to that operation. The caller passes the 68-byte request entry in its list. The key starts at byte 20, so the implementation reads it in four-byte chunks.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_process_builder_exit_request/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_process_builder_exit_request/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_process_builder_exit_request/Statement.lean) cover both Gloas presets. They include the return convention, state and output writes, frame, bounded execution, public traces and non-vacuity.
- The [linked checker](../../tests/runner/check_process_builder_exit_request_linked.py) verifies the leaf and the argument setup, call target and both status checks in `lantern_apply_parent_execution_payload`.
- The [generator](../../tests/generator/process_builder_exit_request.py) supplies 192 cases per preset to the [ETHLIB reference](../../tests/runner/process_builder_exit_request_reference.sh) and [guarded ABI harness](../../tests/runner/process_builder_exit_request.c).

### Performance

The leaf checks the first matching record directly and keeps the running sum in a register. The [benchmark](../../bench/README.md#builder-exit-requests) compares the original calls and the leaf on a mix of accepted and ignored requests.

## Function `lantern_process_sync_aggregate`

Checks the sync committee signature over the previous slot's block root, then pays or penalizes each member and pays the proposer.

### Signature

```
lantern_process_sync_aggregate(state, sync_aggregate, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `sync_aggregate` | input | `SyncAggregate` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, `LANTERN_INVALID_SYNC_AGGREGATE` or `LANTERN_INVALID_AGGREGATE_PUBKEYS`.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- With a key cache in the config (`CONFIG_PUBKEY_CACHE`), some members signed but not all, and every participant's index below the cache's `count`: committee_indices first, then crypto_bls_fast_aggregate_verify_cached of the validators' keys at the participants' indices. It equals eth_fast_aggregate_verify of the participants' keys: at least one key, and each index's key is the member's key. Else the spec's steps.
- committee_indices: all_pubkeys.index(pubkey) of each member, from the cache's SyncIndices when they hold (lantern_sync_indices), else in one pass over the validators. The distinct member keys sit in a hash table of 2 * SYNC_COMMITTEE_SIZE slots, in the scratch the keys of the signature check used. Each key takes the first validator that has it.
- A member key that no validator has: `LANTERN_INVALID_SYNC_AGGREGATE`.
- get_base_reward_per_increment from the total of its get_total_active_balance call, with get_total_active_balance once: both calls get the same state and scratch size.
- Checks the scratch and the room of `state` before any change to `state`.
- Verifies an aggregate signature with `crypto_bls_eth_fast_aggregate_verify` of asm-crypto.
- Combines public keys with the `crypto_bls_g1_*` functions of asm-crypto.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 320 bytes on x86-64 (return address included), 320 bytes on ARM64, 320 bytes on RISC-V.
- Scratch: S(1); before fulu S(2), for lantern_get_beacon_proposer_index.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_sync_aggregate` in the object of altair to gloas, with `_` before it on macOS; `lantern_process_sync_aggregate` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `sync_aggregate`, `config`, `scratch`, `result`.

## Function `lantern_is_attestation_same_slot`

Slot zero always qualifies. At other slots the vote must match the root at its slot and differ from the preceding root.

### Signature

```
lantern_is_attestation_same_slot(state, data, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `data` | input | `AttestationData` |
| `out` | output | u64: 1 or 0 |

### Returns

- `LANTERN_OK`: `out` holds 1 or 0.
- `LANTERN_INVALID_BLOCK_ROOT_SLOT` if either lookup is outside the retained history.
- `LANTERN_INVALID_OVERFLOW` if the vote precedes the state slot but adding the historical window to the vote slot overflows a u64.
- On either error the function leaves `out` unchanged.

### Caller must

- Supply 8-byte aligned, non-wrapping ranges. The readable state includes the slot at offset 48 and the circular block roots at offset 184. Its minimum size is 0x2901e8 bytes on mainnet and 0x1be8 on minimal.
- Supply 128 readable bytes for the attestation data and an 8-byte writable result disjoint from both inputs. The inputs may overlap.
- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Each block, body and operation argument is a valid asm-ssz Value of its type.

### Function does

- Reads the vote slot and immediately writes 1 for slot zero.
- For a nonzero slot, checks that both the slot and its predecessor are available using checked u64 addition. The window is 8192 slots on mainnet and 64 on minimal.
- On success, compares the 32-byte vote root with both history entries and writes the resulting boolean.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), zero bytes on ARM64 and RISC-V.
- The instruction bounds are 55 on x86-64, 60 on ARM64 and 56 on RISC-V. All inputs are public and there are no callees.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_is_attestation_same_slot` in the object of gloas, with `_` before it on macOS; `lantern_is_attestation_same_slot` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `data`, `out`.

### Proofs

- [AttestationSameSlot.agrees](../../lean/Reference/LanternReference/AttestationSameSlot.lean) proves agreement with ETHLIB’s `isAttestationSameSlot` for every represented state and vote. The [vectors](../../tests/generator/is_attestation_same_slot.py) cover both presets, wraparound, error precedence and all 32 root bytes.
- Registered statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_is_attestation_same_slot/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_is_attestation_same_slot/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_is_attestation_same_slot/Statement.lean) cover the result, frame, ABI, step bound and public traces. The [linked checker](../../tests/runner/check_is_attestation_same_slot_linked.py) binds the leaf and both calls from `lantern_attestation_flags` and `lantern_attestation_memo`.
- The environment supplies mapped memory. The RISC-V model uses scalar Sail RAM. The x86-64 and ARM64 models omit the x87 control word and FPCR respectively.

## Function `lantern_compute_ptc`

The payload timeliness committee of a slot: PTC_SIZE members drawn by balance from the slot's committees.

### Signature

```
lantern_compute_ptc(state, slot, cache, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `slot` | input | u64 |
| `cache` | state | [`CommitteeCache`](block-processing.md#type-committeecache), or 0 |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | PTC_SIZE u64 validator indices |

### Returns

- `LANTERN_OK`: `out` holds the committee.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.
- A `LANTERN_INVALID_*` code: a callee failed.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- The seed: sha256(get_seed(state, epoch, DOMAIN_PTC_ATTESTER) + uint_to_bytes(slot)).
- The candidates: the members of each committee of the slot, in committee order, at the end of scratch.
- Then lantern_compute_balance_weighted_selection of them with size PTC_SIZE and no shuffle.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 224 bytes on x86-64 (return address included), 224 bytes on ARM64, 224 bytes on RISC-V.
- Scratch: S(4).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_compute_ptc` in the object of gloas, with `_` before it on macOS; `lantern_compute_ptc` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `slot`, `cache`, `scratch`, `out`.

## Function `lantern_get_ptc`

Look up the payload timeliness committee for a slot in `state.ptc_window`.

### Signature

```
lantern_get_ptc(state, slot, config, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `slot` | input | u64 |
| `config` | input | [`Config`](helpers.md#type-config) |
| `out` | output | PTC_SIZE u64 validator indices |

### Returns

- `LANTERN_OK`: `out` holds the committee.
- `LANTERN_INVALID_PTC_SLOT`: the slot's epoch is before GLOAS_FORK_EPOCH, before the previous epoch, or after the current epoch plus MIN_SEED_LOOKAHEAD.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

- All arguments point to 8-byte-aligned ranges that fit in the address space. Supply readable state through the end of the window, a readable slot word and readable config through the Gloas fork epoch. The output spans 8 × PTC_SIZE writable bytes disjoint from the inputs.

### Function does

- Reject a slot before the fork or outside the three-epoch window. At genesis the current epoch occupies the middle third of the window.
- Copy all validator indices in order on success. Leave the output unchanged on error.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Effects

- Only the output committee can change. The pointer arguments, slots and fork epoch determine the read addresses and branch decisions. All inputs are public.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_ptc` in the object of gloas, with `_` before it on macOS; `lantern_get_ptc` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `slot`, `config`, `out`.

### Reference

[GetPtc](../../lean/Reference/LanternReference/GetPtc.lean) proves agreement with [ETHLIB getPtc](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/PayloadTimeliness.lean#L174) for every represented Gloas state and config on both presets.

### Proofs

- `equal` proves the status, each output word, memory frame, return ABI, stack use and step bound. `publicTrace` and `controlTrace` compare observations and executed instruction paths for equal public inputs. `nonVacuity` supplies an admissible machine and entry.
- Expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_get_ptc/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_get_ptc/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_get_ptc/Statement.lean).
- The [linked check](../../tests/runner/check_get_ptc_linked.py) checks both presets and the argument setup, call destination and continuation in `lantern_validate_payload_attestation_message_gossip`. The leaf has no callees. RISC-V uses a common address displacement into Sail RAM.

### Test vectors

[The generator](../../tests/generator/get_ptc.py) covers every window position, genesis, fork boundaries and slots near the u64 limit. [ETHLIB replay](../../tests/runner/get_ptc_reference.sh) checks both presets. The [mapped harness](../../tests/runner/get_ptc.c) checks every output word, status, canaries and ABI with read-only inputs at both page edges and an interior offset.

### Performance

Inlining the window calculation and copy removes two calls and the stack frame. The cost is a separate implementation of the position check and the copy loop. On Linux x86-64 mainnet, pinned to logical CPU 12 of an AMD EPYC 4345P, the previous and new linked bodies took 22.78 and 21.49 ns per successful 4096-byte lookup, 2.65 and 1.33 ns per window rejection, and 2.66 and 1.33 ns per pre-fork rejection. These are medians of ten alternating pairs of 100,000 calls after one warm-up pair. Each new sample was faster than all previous-body samples for its case. The timings cover this processor and workload only.

## Function `lantern_get_indexed_payload_attestation`

A payload attestation with the sorted committee members whose bits are set.

### Signature

```
lantern_get_indexed_payload_attestation(state, payload_attestation, config, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `payload_attestation` | input | `PayloadAttestation` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `out` | output | `IndexedPayloadAttestation`: its size first |

### Returns

- `LANTERN_OK` writes the offset 168 at byte 8 and the signer count at byte 16. The 48 bytes of attestation data and 96 signature bytes follow. Byte 168 starts the array of ascending u64 validator indices. The sort retains repeated indices. The size word and bytes beyond the indices stay unchanged.
- `LANTERN_BUFFER_TOO_SMALL` leaves the output unchanged when its size is below `168 + 8 * PTC_SIZE`. This check runs first, even when no bits are set.
- `LANTERN_INVALID_PTC_SLOT` leaves the output unchanged when the requested epoch precedes the configured Gloas fork or is outside the previous, current and next epochs.

### Function does

- Selects the cached PTC for the vote slot, scans the aggregation bits in seat order and sorts the selected validator indices in the output. It copies the attestation data and signature verbatim.

### Caller must

- Supply a valid Gloas state with the cached PTC rows, an attestation and a configuration for the same preset. The bit for seat `i` is bit `i % 8` of byte `i / 8`, counting from the low bit.
- Use eight-byte aligned pointers. Keep the output disjoint from all three inputs and initialize its size in the first eight bytes. Full capacity is 4,264 bytes on mainnet or 296 bytes on minimal.

### Function never

- Changes an input, performs an OS call or retains a pointer.

### Limits

- The function and its tail call share the eight-byte x86-64 return slot. Neither uses stack space on ARM64 or RISC-V.

### ABI

- Role L1. Gloas exports `lantern_gloas_get_indexed_payload_attestation` with the platform symbol prefix. The object-local name is `lantern_get_indexed_payload_attestation`.
- All four arguments are pointers in signature order under the section 6 core ABI. The function passes the index array and count pointers to `lantern_sort_u64` by tail jump.

### Verification

The reference relates the cached row to ETHLIB’s `getPtc` and the selected entries, data and signature to `getIndexedPayloadAttestation`. Each ISA proof follows the bit scan, output writes and transfer into the verified sorter. The linked-code check binds the incoming call from `lantern_process_payload_attestation` and the outgoing jump to the sorter in the same profile.

## Function `lantern_is_valid_indexed_payload_attestation`

Non empty and sorted indices, and a valid aggregate signature of their keys.

### Signature

```
lantern_is_valid_indexed_payload_attestation(state, attestation, cache, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `attestation` | input | `IndexedPayloadAttestation` |
| `cache` | state | [`PubkeyCache`](block-processing.md#type-pubkeycache), or 0 |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | u64: 1 or 0 |

### Returns

- `LANTERN_OK`: `out` holds 1 or 0.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short.
- `LANTERN_INVALID_VALIDATOR_INDEX`: the largest index names no validator.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Indices may repeat: the spec checks only that they are sorted.
- Takes the domain of DOMAIN_PTC_ATTESTER at the epoch of the data's slot.
- With a cache whose `count` is above the largest index: crypto_bls_fast_aggregate_verify_cached of the state's validators' keys at the indices; the attestation is the `BlsIndexList` of that call.
- Else crypto_bls_fast_aggregate_verify of the keys, copied to the end of scratch.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 208 bytes on x86-64 (return address included), 208 bytes on ARM64, 208 bytes on RISC-V.
- Scratch: S(0), plus 24 + 48 bytes for each index, rounded up to 8, at the end of scratch.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_is_valid_indexed_payload_attestation` in the object of gloas, with `_` before it on macOS; `lantern_is_valid_indexed_payload_attestation` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `attestation`, `cache`, `scratch`, `out`.

## Function `lantern_process_payload_attestation`

Checks a payload attestation for the parent block at the slot before, and its signature.

### Signature

```
lantern_process_payload_attestation(state, payload_attestation, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `payload_attestation` | input | `PayloadAttestation` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, `LANTERN_INVALID_PAYLOAD_ATTESTATION` for a failed check, or the failed check of a callee.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- The data's beacon block root must be state.latest_block_header.parent_root and its slot + 1 the state's slot.
- Then lantern_get_indexed_payload_attestation into the end of scratch, and lantern_is_valid_indexed_payload_attestation with the config's PubkeyCache.
- Changes nothing in `state`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.
- Scratch: S(0), plus the bytes of an IndexedPayloadAttestation of PTC_SIZE indices and of a BlsPublicKeyList of PTC_SIZE keys.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_payload_attestation` in the object of gloas, with `_` before it on macOS; `lantern_process_payload_attestation` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `payload_attestation`, `config`, `scratch`, `result`.

## Function `lantern_slash_validator`

Exits and slashes a validator, applies its penalty, and pays the proposer and the whistleblower.

### Signature

```
lantern_slash_validator(state, slashed_index, whistleblower_index, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `slashed_index` | input | u64 |
| `whistleblower_index` | input | u64, or a null pointer for the spec's None |
| `config` | input | `Config` |
| `scratch` | scratch | `Scratch` |
| `result` | output | `Result` |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, `LANTERN_INVALID_VALIDATOR_INDEX` or `LANTERN_INVALID_OVERFLOW`.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- The penalty quotient is MIN_SLASHING_PENALTY_QUOTIENT in phase0, _ALTAIR in altair, _BELLATRIX from bellatrix to deneb, and _ELECTRA from electra on.
- The whistleblower quotient is WHISTLEBLOWER_REWARD_QUOTIENT before electra and _ELECTRA from electra on.
- Phase0: the proposer reward is the whistleblower reward // PROPOSER_REWARD_QUOTIENT; altair and later: * PROPOSER_WEIGHT // WEIGHT_DENOMINATOR.
- Gloas: then empties each builder pending payment whose proposer_index is the slashed validator.
- Checks the scratch and the room of `state` before any change to `state`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 160 bytes on ARM64, 160 bytes on RISC-V.
- Scratch: S(1).
- Before fulu: scratch S(2), for lantern_get_beacon_proposer_index.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_slash_validator` in the object of every fork, with `_` before it on macOS; `lantern_slash_validator` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `slashed_index`, `whistleblower_index`, `config`, `scratch`, `result`.

## Function `lantern_is_slashable_attestation_data`

A double vote or a surround vote.

### Signature

```
lantern_is_slashable_attestation_data(data_1, data_2, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `data_1` | input | `AttestationData` |
| `data_2` | input | `AttestationData` |
| `out` | output | u64: 1 or 0 |

### Returns

- `LANTERN_OK`, always.

### Caller must

- Pass valid, readable 128-byte pointers for `data_1` and `data_2` (`AttestationData`, `include/types.inc`), and a valid, writable 8-byte pointer for `out`, each 8-byte aligned (`data_1 % 8 == 0`, `data_2 % 8 == 0`, `out % 8 == 0`), fitting within 64-bit address space (`Fits data_1 128`, `Fits data_2 128`, `Fits out 8`), and with `data_1` and `data_2` disjoint from `out` (`Apart data_1 128 out 8`, `Apart data_2 128 out 8`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Compares the two 128-byte `AttestationData` values (`slot`, `index`, `beacon_block_root`, `source.{epoch,root}`, `target.{epoch,root}`) word-by-word across all 16 8-byte little-endian words:
  - Double vote: if `data_1 != data_2` and `data_1.target.epoch == data_2.target.epoch` (at offset `0x58`), stores `1`.
  - Surround vote: if `data_1.source.epoch < data_2.source.epoch` (at offset `0x30`) and `data_2.target.epoch < data_1.target.epoch` (at offset `0x58`), stores `1`.
  - Otherwise stores `0`.
- Writes `1` or `0` as an 8-byte little-endian `u64` to `out` and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_is_slashable_attestation_data` in the object of every fork, with `_` before it on macOS; `lantern_is_slashable_attestation_data` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `data_1`, `data_2`, `out`.

### Reference

- `lean/Reference/LanternReference/IsSlashableAttestationData.lean`: `Lantern.Reference.IsSlashableAttestationData.spec` backed by `ImportedEthLib` (`EthLib.Consensus.isSlashableAttestationData`), with `Lantern.Reference.IsSlashableAttestationData.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_is_slashable_attestation_data.Equal`): `Lantern.X86_64.lantern_is_slashable_attestation_data.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 107`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_is_slashable_attestation_data.Equal`): `Lantern.ARM64.lantern_is_slashable_attestation_data.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 126`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_is_slashable_attestation_data.Equal`): `Lantern.RISCV64.lantern_is_slashable_attestation_data.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 125`, `stackBound = 0`).

## Function `lantern_is_valid_indexed_attestation`

Non empty, sorted and unique indices, and a valid aggregate signature of their keys; gloas also bounds the indices.

### Signature

```
lantern_is_valid_indexed_attestation(state, indexed_attestation, cache, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `indexed_attestation` | input | `IndexedAttestation` |
| `cache` | state | [`PubkeyCache`](block-processing.md#type-pubkeycache), or 0 |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | u64: 1 or 0 |

### Returns

- `LANTERN_OK`: `out` holds 1 or 0.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Gloas: `out` is 0 for more than MAX_VALIDATORS_PER_COMMITTEE * MAX_COMMITTEES_PER_SLOT indices, the bound the progressive list no longer gives.
- `cache` is a `PubkeyCache` or 0. With 0, bls.FastAggregateVerify is crypto_bls_fast_aggregate_verify of the keys, which validates each.
- With a cache whose `count` is above the largest index: crypto_bls_fast_aggregate_verify_cached of the state's validators' keys at the attesting indices. It is an asm-crypto custom function, functionally equivalent to bls.FastAggregateVerify of those keys.
- The indexed attestation itself is the `BlsIndexList` of that call: its `attesting_indices` sit at the list's offset and count.
- With a cache whose `count` is at or below the largest index: as with no cache.
- lantern_process_attestation, lantern_on_attestation and the gossip check of an aggregate's signature (networking.md) run it as an L0 form that also takes the attestation and the `CommitteeCache` its indexed attestation came from. With both caches, that form may take the keys' sum from the cache's key sums:
- For each committee of the attestation, in order: the committee's `KeySum` plus the negated key of each member without its bit, when fewer members lack the bit than have it; else the key of each member with the bit. All by crypto_bls_g1_add, from the point at infinity, each key from its `PubkeyCache` entry.
- Then crypto_bls_verify of crypto_bls_g1_compress of the sum, the signing root and the signature. bls.FastAggregateVerify is CoreVerify of point_to_pubkey of the keys' sum, and the order of the additions does not change the point.
- A `KeySum` of status 0 is made at first use. Before, crypto_bls_fast_aggregate_verify_cached of the members whose entries do not hold their keys, with the signing root and signature, fills those entries; its result is not used.
- It takes the key sums only when they save at least `KEYSUM_MIN_SAVED` additions: present - absent - 1 for each committee whose sum it takes. A first pass over the bits counts them.
- The form verifies as above, with crypto_bls_fast_aggregate_verify_cached, when the key sums save fewer additions, the epoch has no entry, a sum has status 2, a key's entry does not hold the key, or the bits do not match the committees.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.
- Scratch: S(7): the public keys take 48 bytes each.
- The L0 form: also 24 + 8 * MAX_VALIDATORS_PER_COMMITTEE bytes at the end of scratch for the members whose entries it fills.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_is_valid_indexed_attestation` in the object of every fork, with `_` before it on macOS; `lantern_is_valid_indexed_attestation` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `indexed_attestation`, `cache`, `scratch`, `out`.

## Function `lantern_get_committee_indices`

The indices of the set bits of committee_bits, ascending.

### Signature

```
lantern_get_committee_indices(committee_bits, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `committee_bits` | input | `Bitvector[MAX_COMMITTEES_PER_SLOT]` |
| `out` | output | [`IndexList`](helpers.md#type-indexlist) |

### Returns

- `LANTERN_OK`, always.

### Caller must

- Supported fork: `electra` through `gloas`.
- `committee_bits` points to a valid `Bitvector[MAX_COMMITTEES_PER_SLOT]` (`8` bytes mainnet, `1` byte minimal), fitting in 64-bit address space (`Fits committee_bits (committeeBitsBytes preset)`).
- `out` points to an 8-byte aligned (`out % 8 == 0`) `IndexList` buffer with room for at least `MAX_COMMITTEES_PER_SLOT` `u64` entries (`64` mainnet, `4` minimal), fitting in 64-bit address space (`Fits out (24 + 8 * MAX_COMMITTEES_PER_SLOT)`, i.e. `536` bytes mainnet, `56` bytes minimal), and byte-disjoint from `committee_bits` (`Apart committee_bits (committeeBitsBytes preset) out (outMinBytes preset)`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with stack/return alignment and disjoint code, stack, and writable `out` regions.

### Function does

- Scans bit indices `0 .. MAX_COMMITTEES_PER_SLOT - 1` of `committee_bits` in ascending order (`bitAt m committee_bits idx`), writing each set index as an 8-byte little-endian `u64` at `out + 24 + 8 * k` (matching `EthLib.Consensus.getCommitteeIndices`).
- Preserves `out.size` at `out + 0`, sets `out.offset := 24` at `out + 8`, sets `out.count := indices.length` at `out + 16`, leaves all bytes outside `out .. out + outMinBytes preset` unchanged, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_committee_indices` in the object of electra to gloas, with `_` before it on macOS; `lantern_get_committee_indices` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `committee_bits`, `out`.

### Reference

- `lean/Reference/LanternReference/GetCommitteeIndices.lean`: `Lantern.Reference.GetCommitteeIndices.spec` backed by `ImportedEthLib` (`EthLib.Consensus.getCommitteeIndices`), with `Lantern.Reference.GetCommitteeIndices.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_get_committee_indices.Equal`): `Lantern.X86_64.lantern_get_committee_indices.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 11 + 8 * MAX_COMMITTEES_PER_SLOT`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_get_committee_indices.Equal`): `Lantern.ARM64.lantern_get_committee_indices.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 12 + 10 * MAX_COMMITTEES_PER_SLOT`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_get_committee_indices.Equal`): `Lantern.RISCV64.lantern_get_committee_indices.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 12 + 12 * MAX_COMMITTEES_PER_SLOT`, `stackBound = 0`).

## Function `lantern_get_committee_count_per_slot`

max(1, min(MAX_COMMITTEES_PER_SLOT, active validators // SLOTS_PER_EPOCH // TARGET_COMMITTEE_SIZE)).

### Signature

```
lantern_get_committee_count_per_slot(state, epoch, cache, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `epoch` | input | u64 |
| `cache` | state | [`CommitteeCache`](block-processing.md#type-committeecache), or 0 |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | u64 |

### Returns

- `LANTERN_OK` writes the committee count to `out`.
- `LANTERN_BUFFER_TOO_SMALL` leaves `out` unchanged when the scratch extent is below S(1), including on cache hits.

### Caller must

- Supply a valid `BeaconState` with an in-range validator list. Each validator occupies 128 bytes.
- Align each buffer to eight bytes. Establish its accessible extent independently and set each size header to that extent. Supply at least the eight-byte scratch header.
- Keep the inputs stable. Reserve `out`, `scratch` and any cache for this call, separate from one another, the inputs, stack and code.
- Pass zero for no cache, or supply a [CommitteeCache](#type-committeecache) for the same chain. For each matching entry, the shuffled indices must be a permutation of the active validator indices for the epoch.
- Treat the inputs, cache, size headers, call timing and results as public. The caller controls preparation, invocation and use of the result.

### Function does

- Checks S(1) before reading any cache entry.
- For a supplied cache, obtains the attester seed with `lantern_get_seed`, completes the key with [lantern_committee_key](#function-lantern_committee_key) and searches with [lantern_committee_find](#function-lantern_committee_find). A hit supplies the active count.
- Falls back to the registry when the cache is absent, the seed overflows or the key is missing. Counts validators with activation epoch at most `epoch` and exit epoch greater than `epoch`.
- Returns one without scanning when even the whole registry would give at most one committee per slot. Stops scanning once the maximum is reached.

### Function never

- Changes the inputs, cache or scratch buffer.
- Retains a pointer or makes an OS call.

### Limits

- The frame uses 336 bytes on all three ISAs, including the x86-64 return address.
- Including callees, the stack bound is 1,072 bytes on x86-64 and RISC-V and 976 bytes on ARM64.
- S(1) requires 1,048,600 bytes plus eight bytes per validator. Only the size header is read.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_committee_count_per_slot` in the object of every fork, with `_` before it on macOS; `lantern_get_committee_count_per_slot` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `epoch`, `cache`, `scratch`, `out`.

### Reference

- The [Lean contract](../../lean/Reference/LanternReference/GetCommitteeCountPerSlot.lean) uses ETHLIB's `getCommitteeCountPerSlot`. The [registry proof](../../lean/Proofs/LanternProofs/GetCommitteeCountPerSlot/Count.lean) covers both presets and all eight forks.
- The [agreement proof](../../lean/Proofs/LanternProofs/GetCommitteeCountPerSlot/Agreement.lean) covers the cache invariant and the scan bounds.

### Proofs

- `equal` covers status, result, preservation, access bounds, calls, return registers and termination. The statements also check non-vacuity and two-run equality of the architectural control and public traces on [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_get_committee_count_per_slot/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_get_committee_count_per_slot/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_get_committee_count_per_slot/Statement.lean).
- The [linked-code check](../../tests/runner/check_get_committee_count_per_slot_linked.py) checks caller sites, the count routine and its transitive call targets. The loader preserves the checked bytes and relative placements.

## Function `lantern_compute_committee`

indices[shuffled index] for each index from len(indices) * index // count to len(indices) * (index + 1) // count.

### Signature

```
lantern_compute_committee(indices, seed, index, count, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `indices` | input | [`IndexList`](helpers.md#type-indexlist) of validator indices |
| `seed` | input | Bytes32 |
| `index` | input | u64: the committee's index |
| `count` | input | u64: the committees |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | [`IndexList`](helpers.md#type-indexlist) |

### Caller must

- Pass six eight-byte-aligned pointers. Read-only inputs may overlap.
- Provide a valid `IndexList` with capacity in bytes at offset 0, data offset 24 at offset 8 and length n at offset 16. The length is at most 2^40.
- Give each writable buffer at least eight bytes. Its first little-endian u64 holds the full capacity in bytes, including the header.
- Keep the entire scratch and output buffers separate from each other and from all inputs.

### Function does

- Return `LANTERN_INVALID_SHUFFLED_INDEX` (5) if count is zero.
- Return `LANTERN_INVALID_OVERFLOW` (4) if index + 1 or either endpoint product overflows a u64.
- Divide the two products by count, rounding down. If the resulting half-open interval is nonempty and extends beyond n, return `LANTERN_INVALID_SHUFFLED_INDEX` (5).
- For an interval of length k, return `LANTERN_BUFFER_TOO_SMALL` (1) if output has fewer than 24 + 8k bytes.
- On success, write the data offset 24, length k and selected validator indices to the output. For each position in the interval, use `lantern_compute_shuffled_index` with the supplied seed and n to select an input entry. Return `LANTERN_OK` (0). An empty interval yields an empty list.
- Preserve the output capacity and all scratch bytes. On any error preserve the entire output.

### Function never

- Modifies inputs, makes an OS call or retains a pointer after returning.

### Limits

- Each ISA uses 128 stack bytes, including the x86-64 return address. Including callees, the bounds are 960 bytes on x86-64, 864 on ARM64 and 928 on RISC-V.
- The inputs and capacities are public. Initial contents beyond the scratch and output headers do not affect the trace.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_compute_committee` in the object of every fork, with `_` before it on macOS; `lantern_compute_committee` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `indices`, `seed`, `index`, `count`, `scratch`, `out`.

## Function `lantern_get_beacon_committee`

lantern_compute_committee over the epoch's active validators with its DOMAIN_BEACON_ATTESTER seed.

### Signature

```
lantern_get_beacon_committee(state, slot, index, cache, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `slot` | input | u64 |
| `index` | input | u64: the committee index |
| `cache` | state | [`CommitteeCache`](block-processing.md#type-committeecache), or 0 |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | [`IndexList`](helpers.md#type-indexlist) |

### Returns

- `LANTERN_OK`: `out` holds the committee.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.
- `LANTERN_INVALID_OVERFLOW` or `LANTERN_INVALID_SHUFFLED_INDEX`: a spec check failed.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Before looking up a cache entry, obtain the attester seed with `lantern_get_seed`, then complete the key with [lantern_committee_key](#function-lantern_committee_key). Skip the lookup if either call fails.
- `cache` is a `CommitteeCache` or 0. With a cache, the committee is the slice from len(indices) * index // count to len(indices) * (index + 1) // count of the shuffled list of the epoch's entry: the entry whose `epoch`, `seed`, `decision_root` and `genesis_validators_root` are those of the state, else a new one, made with lantern_compute_shuffled_permutation of the active validators and the seed, in the place of `next`, which moves on by one. It is the committee of lantern_compute_committee: entry i is indices[compute_shuffled_index(i, len(indices), seed)].
- The decision root of epoch E: get_block_root_at_slot of the last slot of epoch E - 5, from epoch 5 on; of slot 0 before, or zero at slot 0. The active validators of E are fixed by the state at the end of epoch E - 5: an activation or an exit (initiate_validator_exit, compute_activation_exit_epoch) takes effect 1 + MAX_SEED_LOOKAHEAD epochs after the epoch that sets it. So one decision root gives one set of active validators, and with the seed and the genesis validators root, one shuffled list.
- More active validators than the cache's `validators`: no entry.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 416 bytes on x86-64 (return address included), 416 bytes on ARM64, 416 bytes on RISC-V.
- Scratch: S(2).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_beacon_committee` in the object of every fork, with `_` before it on macOS; `lantern_get_beacon_committee` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `slot`, `index`, `cache`, `scratch`, `out`.

## Function `lantern_get_attesting_indices`

The members of the attestation's committees whose aggregation bits are set, ascending and unique.

### Signature

```
lantern_get_attesting_indices(state, attestation, cache, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `attestation` | input | `Attestation` |
| `cache` | state | [`CommitteeCache`](block-processing.md#type-committeecache), or 0 |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | [`IndexList`](helpers.md#type-indexlist) |

### Returns

- `LANTERN_OK`: `out` holds the indices.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.
- `LANTERN_INVALID_ATTESTATION`: the aggregation bits do not fit the committees.
- The statuses of lantern_get_beacon_committee.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Before electra: the committee of data.index. A phase0 PendingAttestation, whose aggregation_bits and data sit where those of an Attestation are, is a valid input.
- Electra and later: the committees of committee_bits, in order.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 144 bytes on ARM64, 144 bytes on RISC-V.
- Scratch: S(4).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_attesting_indices` in the object of every fork, with `_` before it on macOS; `lantern_get_attesting_indices` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `attestation`, `cache`, `scratch`, `out`.

## Function `lantern_get_indexed_attestation`

The attestation's data and signature with its sorted attesting indices.

### Signature

```
lantern_get_indexed_attestation(state, attestation, cache, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `attestation` | input | `Attestation` |
| `cache` | state | `CommitteeCache`, or 0 |
| `scratch` | scratch | `Scratch` |
| `out` | output | `IndexedAttestation` value; its `size` set by the caller |

### Returns

- `LANTERN_OK`: `out` holds the `IndexedAttestation`.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.
- The statuses of lantern_get_attesting_indices.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.
- Scratch: S(4).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_indexed_attestation` in the object of every fork, with `_` before it on macOS; `lantern_get_indexed_attestation` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `attestation`, `cache`, `scratch`, `out`.

## Function `lantern_get_attestation_participation_flag_indices`

The flags of a matching source, target and head within their delays.

### Signature

```
lantern_get_attestation_participation_flag_indices(state, data, inclusion_delay, out) -> status                (altair to fulu)
lantern_get_attestation_participation_flag_indices(state, data, inclusion_delay, parent_slot, out) -> status   (gloas)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `data` | input | `AttestationData` |
| `inclusion_delay` | input | u64 |
| `parent_slot` | input | u64: the slot of the parent block; gloas only |
| `out` | output | [`IndexList`](helpers.md#type-indexlist) of flag indices |

### Returns

- `LANTERN_OK`: `out` holds the flags as an `IndexList`.
- `LANTERN_INVALID_SOURCE`: the source is not the justified checkpoint.
- `LANTERN_INVALID_BLOCK_ROOT_SLOT`: a block root is out of range.
- `LANTERN_INVALID_ATTESTATION`: gloas only, an attestation for the block of its own slot (lantern_is_attestation_same_slot) has data.index 1.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- Altair to capella: the target flag also needs inclusion_delay <= SLOTS_PER_EPOCH.
- Gloas: a matching head also needs the payload to match: for an attestation of its own slot's block, data.index 0; else data.index equal to execution_payload_availability[parent_slot % SLOTS_PER_HISTORICAL_ROOT].

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 208 bytes on x86-64 (return address included), 208 bytes on ARM64, 208 bytes on RISC-V. In gloas it jumps to lantern_attestation_flags with `available` 0, and the stack is that one's.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_attestation_participation_flag_indices` in the object of altair to gloas, with `_` before it on macOS; `lantern_get_attestation_participation_flag_indices` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `data`, `inclusion_delay`, `out`; gloas: `state`, `data`, `inclusion_delay`, `parent_slot`, `out`.

## Function `lantern_attestation_flags`

Gloas get_attestation_participation_flag_indices with the parent's payload made available first.

### Signature

```
lantern_attestation_flags(state, data, inclusion_delay, parent_slot, out, available) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `data` | input | `AttestationData` |
| `inclusion_delay` | input | u64 |
| `parent_slot` | input | u64: the slot of the parent block |
| `out` | output | [`IndexList`](helpers.md#type-indexlist) of flag indices |
| `available` | input | u64 in a register: 1 or 0 |

### Returns

- As lantern_get_attestation_participation_flag_indices of gloas.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- lantern_get_attestation_participation_flag_indices of gloas, with the payload index of the parent the OR of `available` and the state's `execution_payload_availability` bit of `parent_slot`.
- With `available` 1 it gives the flags of an attestation of a block whose bid builds on its parent's payload, as process_parent_execution_payload sets that bit before the block's attestations; node.md, lantern_node_block_rewards, reads them on the block's pre-state.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 208 bytes on x86-64 (return address included), 208 bytes on ARM64, 208 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_attestation_flags`, local to its object (gloas).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer but `available`.
- Argument order: `state`, `data`, `inclusion_delay`, `parent_slot`, `out`, `available`.


## Function `lantern_get_beacon_proposer_index`

The proposer of state.slot: state.proposer_lookahead[state.slot % SLOTS_PER_EPOCH] from fulu on; before fulu, lantern_compute_proposer_index of the active validators with the seed of the slot.

### Signature

```
lantern_get_beacon_proposer_index(state, out) -> status                 (fulu, gloas)
lantern_get_beacon_proposer_index(state, scratch, out) -> status        (before fulu)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch), before fulu only |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`: `out` holds the proposer. Fulu and gloas always return it.
- `LANTERN_BUFFER_TOO_SMALL`: before fulu, `scratch` has fewer than S(2) bytes.
- Before fulu, the statuses of lantern_get_seed and lantern_compute_proposer_index.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Before fulu: seed = sha256(get_seed(state, epoch, DOMAIN_BEACON_PROPOSER) + uint_to_bytes(state.slot)).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 192 bytes on x86-64 (return address included), 192 bytes on ARM64, 192 bytes on RISC-V.
- Before fulu: scratch S(2).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_beacon_proposer_index` in the object of every fork, with `_` before it on macOS; `lantern_get_beacon_proposer_index` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `scratch`, `out` before fulu; `state`, `out` in fulu and gloas.

## Function `lantern_get_set_bit_count`

The set bits of a bit vector of length bits.

### Signature

```
lantern_get_set_bit_count(bits, length, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `bits` | input | bytes of a bit vector |
| `length` | input | u64: the bits of `bits` |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`, always.

### Caller must

- Pass a readable, 8-byte aligned, non-wrapping `u64` pointer for `length` (`length % 8 == 0`, `Fits length 8`) with bit count `n = u64At m length < 2^63`, a readable, non-wrapping byte buffer for `bits` of `byteLen n = (n + 7) / 8` bytes (`Fits bits (byteLen n)`), and a writable, 8-byte aligned, non-wrapping `u64` pointer for `out` (`out % 8 == 0`, `Fits out 8`) that is byte-disjoint from both `bits` (`Apart out 8 bits (byteLen n)`) and `length` (`Apart out 8 length 8`); `bits` and `length` may overlap as read-only inputs.
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Reads the `u64` bit length `n = u64At m length` and the `byteLen n` packed bytes at `bits` (bit `i` at bit `i % 8` of byte `bits + i / 8`), counts the set (`1`) bits (`EthLib.Base.BitVec.cpop`), writes the count as a `u64` (`HoldsU64 m' out (setBitCount m bits n)`) to `out`, leaves all other memory unchanged, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_set_bit_count` in the object of every fork, with `_` before it on macOS; `lantern_get_set_bit_count` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `bits`, `length`, `out`.

### Reference

- `lean/Reference/LanternReference/GetSetBitCount.lean`: `Lantern.Reference.GetSetBitCount.spec` backed by `ImportedEthLib` (`EthLib.Base.BitVec.toNat_cpop_eq_sum`, `EthLib.Serialization.Ssz.Packing`), with `Lantern.Reference.GetSetBitCount.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_get_set_bit_count.Equal`): `Lantern.X86_64.lantern_get_set_bit_count.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 6 * n + 8`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_get_set_bit_count.Equal`): `Lantern.ARM64.lantern_get_set_bit_count.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 10 * n + 8`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_get_set_bit_count.Equal`): `Lantern.RISCV64.lantern_get_set_bit_count.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 10 * n + 7`, `stackBound = 0`).

## Function `lantern_xor`

The byte wise xor of two Bytes32.

### Signature

```
lantern_xor(bytes_1, bytes_2, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `bytes_1` | input | Bytes32 |
| `bytes_2` | input | Bytes32 |
| `out` | output | Bytes32 |

### Returns

- `LANTERN_OK`, always.

### Caller must

- Pass readable, 8-byte aligned, non-wrapping 32-byte `Bytes32` pointers for `bytes_1` (`bytes_1 % 8 == 0`, `Fits bytes_1 32`) and `bytes_2` (`bytes_2 % 8 == 0`, `Fits bytes_2 32`), and a writable, 8-byte aligned, non-wrapping 32-byte `Bytes32` pointer for `out` (`out % 8 == 0`, `Fits out 32`), with `out` byte-disjoint from both `bytes_1` (`Apart out 32 bytes_1 32`) and `bytes_2` (`Apart out 32 bytes_2 32`); `bytes_1` and `bytes_2` may overlap as read-only inputs.
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Reads the 32 bytes at `bytes_1` and the 32 bytes at `bytes_2`, writes `bytes_1[i] ^^^ bytes_2[i]` for `i < 32` (`EthLib.Base.xorByteArray`) to `out`, leaves all other memory unchanged, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_xor` in the object of every fork, with `_` before it on macOS; `lantern_xor` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `bytes_1`, `bytes_2`, `out`.

### Reference

- `lean/Reference/LanternReference/Xor.lean`: `Lantern.Reference.Xor.spec` backed by `ImportedEthLib` (`EthLib.Base.xorByteArray`, `EthLib.Base.xorBytes`), with `Lantern.Reference.Xor.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_xor.Equal`): `Lantern.X86_64.lantern_xor.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 10`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_xor.Equal`): `Lantern.ARM64.lantern_xor.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 12`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_xor.Equal`): `Lantern.RISCV64.lantern_xor.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 18`, `stackBound = 0`).

## Function `lantern_committee_cache_size`

The bytes of a `CommitteeCache` for a number of validators.

### Signature

```
lantern_committee_cache_size(validators, size) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `validators` | input | u64: the number of validators |
| `size` | output | u64 |

### Caller must

- Provide a readable 8-byte `validators` buffer and a writable 8-byte `size` buffer, each aligned to 8 bytes and disjoint from one another, the code and the stack.
- Use the size only after checking that the call succeeded.

### Returns

- `LANTERN_OK` (0) when the computed size fits in a u64. The function writes that size.
- `LANTERN_INVALID_OVERFLOW` (4) when the computed size exceeds the largest u64. The function preserves all eight output bytes.

### Function does

- Computes `COMMITTEE_CACHE_FIXED` + `COMMITTEE_CACHE_ENTRIES` * (`CommitteeEntry__mem` + 24 + 8 * `validators` + `KEYSUM_BLOCK_BYTES`) bytes.
- Accepts every u64 validator count. All counts through the preset's validator registry limit fit in a u64 size.
- Treats the validator count as public. It determines whether the function writes a size or returns overflow.

### Reference

- [Lantern cache layout and checked sizing specification](../../lean/Reference/LanternReference/CommitteeCacheSize.lean).
- [ETHLIB preset fields](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Preset.lean#L227-L247), [ETHLIB Preset projections](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Preset.lean#L303-L310) and [ETHLIB checked u64 conversion](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Uint64.lean#L46-L53).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 32 bytes on x86-64 (return address included), 32 bytes on ARM64, 32 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_committee_cache_size` in the object of every fork, with `_` before it on macOS; `lantern_committee_cache_size` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `validators`, `size`.

### Proofs

- **x86-64** checks the return state, 32-byte frame, 12-step bound and public trace for Linux, Windows and macOS. The model checks MXCSR and the ABI vector harness also checks x87 control-word preservation. [`equal` and `publicTrace` statements](../../tests/runner/lean/Registered/X86_64/lantern_committee_cache_size/Statement.lean).
- **ARM64** checks the return state, 32-byte frame, 15-step bound and public trace for Linux, Windows and macOS. The return proof includes X18, X19–X30, all vector registers and FPSR. The ABI vector harness also checks FPCR preservation. [`equal` and `publicTrace` statements](../../tests/runner/lean/Registered/ARM64/lantern_committee_cache_size/Statement.lean).
- **RISC-V** checks the return state, 32-byte frame, 16-step bound and public trace for Linux. The pinned Sail model proves LP64D floating-point register and status preservation. The proof uses the physical RAM window `[0x80000000, 0x100000000)`. [`equal` and `publicTrace` statements](../../tests/runner/lean/Registered/RISCV64/lantern_committee_cache_size/Statement.lean).

### Linked executables

The linked-image check verifies the exact leaf bytes, call destinations and overflow fallback across Linux, Windows and macOS. The runtime vectors exercise both presets, the overflow boundary and byte preservation. The mapped RISC-V witness uses the final Linux minimal phase0 entry and return addresses rebased by `0x80000000`. The loader establishes the modeled code placement and permissions, and the caller establishes the argument and stack spans. [Executable checker](../../tests/runner/check_committee_cache_size_linked.py) · [Direct vectors](../../tests/runner/committee_cache_size.py).

## Function `lantern_committee_cache_init`

Lays out an empty `CommitteeCache` for a number of validators.

### Signature

```
lantern_committee_cache_init(validators, cache) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `validators` | input | Readable little-endian u64 validator count |
| `cache` | output | [`CommitteeCache`](#type-committeecache) with a caller-initialized size header |

### Returns

- `LANTERN_OK` (0) when the exact required size fits the accessible cache extent.
- `LANTERN_INVALID_OVERFLOW` (4) when the exact required size exceeds the largest u64. This check precedes the capacity check.
- `LANTERN_BUFFER_TOO_SMALL` (1) when the exact required size fits in a u64 and exceeds the accessible extent.

### Caller must

- Provide an 8-byte aligned, readable input and a disjoint 8-byte aligned cache output. Keep the complete output extent disjoint from code, constants and the callee frame.
- Establish the readable and writable cache extent separately from the header. Provide at least 8 accessible bytes and write the actual byte extent as a little-endian u64 at offset 0.
- Serialize initialization and all other accesses to the cache until the call returns. Leave the input and size header unchanged while sizing and initializing the same allocation.

### Function does

- Accepts every u64 validator count and checks the same preset-dependent size as [`lantern_committee_cache_size`](#function-lantern_committee_cache_size).
- Writes the validator count and resets the next entry index to zero on success. Clears the eight-byte valid marker of each of the four entries.
- Preserves the size header and all bytes outside those six fields on success. All other output bytes may be arbitrary at entry and remain unused while the cache is empty.
- Preserves the complete cache byte for byte on either failure. The count and accessible extent are public and determine the status and architectural memory access pattern.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.
- Reads any pre-call output bytes beyond the required size header.

### Limits

- Stack of its own: 32 bytes on x86-64 (return address included), 32 bytes on ARM64, 32 bytes on RISC-V.
- A successful call writes six eight-byte words and clears exactly four entry markers for either preset.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_committee_cache_init` in the object of every fork, with `_` before it on macOS; `lantern_committee_cache_init` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `validators`, `cache`.

### Reference

- [Lantern cache initialization and checked capacity](../../lean/Reference/LanternReference/CommitteeCacheInit.lean).
- [ETHLIB preset fields](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Preset.lean#L227-L247) and [ETHLIB checked u64 conversion](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Uint64.lean#L46-L53).

### Proofs

The `equal` theorem covers the exact status and cache bytes for every u64 count, the six success writes and the output preserved on either failure. It also checks the frame, preserved modeled ABI state, return and bounded steps. The `controlTrace` and `publicTrace` theorems cover two runs with the same public inputs. The caller lemma uses successful checked sizing, the same validator count and the exact header of the accessible mapping to establish successful initialization. [Caller lemma](../../lean/Reference/LanternReference/CommitteeCacheInit.lean).

- **x86-64** uses a 37-step bound and checks the System V return state including MXCSR, FS base and GS base. The ABI harness checks the x87 control word outside this return theorem. [Proof statements](../../tests/runner/lean/Registered/X86_64/lantern_committee_cache_init/Statement.lean).
- **ARM64** uses a 40-step bound and checks the AAPCS64 return state including X18, the link register, all vector registers and FPSR. The ABI harness checks FPCR outside this return theorem. [Proof statements](../../tests/runner/lean/Registered/ARM64/lantern_committee_cache_init/Statement.lean).
- **RISC-V** uses a 40-step bound and the pinned RV64GC Sail semantics. The LP64D return proof checks preserved integer and floating-point registers and floating-point state. The modeled entry and resume addresses share a load bias of `0x80000000` into the Sail physical RAM window. [Proof statements](../../tests/runner/lean/Registered/RISCV64/lantern_committee_cache_init/Statement.lean).

### Linked executables

The linked checker verifies the exact production bytes, fork dispatch, sizer and allocator calls, cache header and status branches through publication. It can emit a Lean placement certificate for each linked entry and caller resume address. [Executable checker](../../tests/runner/check_committee_cache_init_linked.py).

### Test vectors

- The generator derives expected statuses and the four valid marker offsets from the capacity and layout of both ETHLIB presets. The runner checks the complete cache, input, guard bytes and ABI state over two different initial fills. [Generator](../../tests/generator/committee_cache_init.py) · [Runner](../../tests/runner/committee_cache_init.py).

## Function `lantern_pubkey_cache_size`

Computes the bytes required for a `PubkeyCache` with the requested capacity.

### Signature

```
lantern_pubkey_cache_size(validators, size) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `validators` | input | Pointer to a little-endian `u64` count |
| `size` | output | Pointer to a little-endian `u64` byte size |

### Returns

- `LANTERN_OK` (0) when the exact size fits in a `u64`.
- `LANTERN_INVALID_OVERFLOW` (4) when the exact size exceeds `2^64 - 1`. All eight bytes at `size` retain their entry values.

### Caller must

- Provide an 8-byte aligned, readable count and an 8-byte aligned, writable output. Supply the two full eight-byte ranges independently. The ranges must fit in the address space and be byte-disjoint.
- Keep both ranges live throughout the call, protect the count from concurrent writes, and own the output exclusively. Provide the stack, return address and loaded code required by the core ABI.
- Check the status before reading the result or obtaining storage for a cache. The app continues along its optional-cache path when the requested size overflows.
- Treat the requested count, addresses, preset and fork as public when preparing and invoking the function. The fit decision may be disclosed through status and the branch trace.

### Function does

- Computes `PUBKEY_ENTRIES + CRYPTO_BLS_ENTRY_BYTES * validators` in exact arithmetic. The preset-specific prefix contains the four fixed fields, the [SigTable](#type-sigtable) and the aligned SyncIndices. Each entry occupies 152 bytes.
- Accepts the entire `u64` count domain. On success it stores exactly one `u64`, ignoring the previous output contents.
- Branches on whether the requested size fits. Its instruction and address traces depend on that public decision and the public addresses.

### Function never

- Writes through `validators` or changes memory outside its stack and the successful output.
- Invokes a callee, allocates or acquires a resource, makes an OS call, or retains a pointer.

### Effects

- The only persistent effect is the eight-byte size store on success. Overflow leaves the caller's memory and resources unchanged.

### Limits

- Stack of its own: 32 bytes on x86-64 (return address included), 32 bytes on ARM64, 32 bytes on RISC-V.
- The fixed prefixes occupy 33,558,624 bytes for mainnet and 33,554,784 bytes for minimal. The greatest capacities with representable sizes are 121,360,158,379,447,322 and 121,360,158,379,447,347 validators, respectively.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_pubkey_cache_size` and, in LX builds, `lx_lantern_<fork>_pubkey_cache_size`, with a leading underscore on macOS. The spelling inside each fork object is `lantern_pubkey_cache_size`.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `validators`, `size`.

### Reference

- [Lantern.Reference.PubkeyCacheSize.spec](../../lean/Reference/LanternReference/PubkeyCacheSize.lean) defines the pointer and status contract using the [PubkeyCache layout](#type-pubkeycache), the pinned [asm-crypto entry layout](https://github.com/bitminetech/asm-crypto/blob/160e3959870a236ec4affc7b8c9d89bd58dbb77e/docs/reference/bls-signatures.md#type-blskeycache), and pinned EthLib's [preset constants](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Preset.lean) and [checked arithmetic](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Uint64.lean). The proof of the threshold uses the exact unbounded size. The protocol validator limit fits under both thresholds.

### Proofs

- The baseline `equal` statements cover status, output, memory preservation, permitted accesses, return ABI, bounds and effects. The corresponding `publicTrace` statements cover the public-data trace. [x86-64 statement](../../tests/runner/lean/Registered/X86_64/lantern_pubkey_cache_size/Statement.lean), [ARM64 statement](../../tests/runner/lean/Registered/ARM64/lantern_pubkey_cache_size/Statement.lean), [RISC-V statement](../../tests/runner/lean/Registered/RISCV64/lantern_pubkey_cache_size/Statement.lean).
- The [linked-image check](../../tests/runner/check_pubkey_cache_size_linked.py) binds the proof image to the exact callable bodies at their linked virtual addresses and verifies the matching fork and LX targets and caller overflow guards. It relies on the assembler, linker, extraction tools and loader to provide the recorded immutable text under the platform's load mapping.

### Test vectors

- The [independent vector generator](../../tests/generator/direct/pubkey_cache_size.py) calculates the expected size from the documented layout. Cases cover zero, the protocol validator limit, both preset-specific overflow boundaries and the full count domain. The [direct vector runner](../../tests/runner/pubkey_cache_size.py) checks the status, output, guard words, retained registers and stack watermark with different initial output bytes. For mapped evidence, it executes the checked linked leaf spans under the corresponding Linux ISA calling convention. Native linked runs exercise the target format and ABI directly.

## Function `lantern_pubkey_cache_init`

Initializes an empty `PubkeyCache` for the requested validator capacity.

### Signature

```
lantern_pubkey_cache_init(validators, cache) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `validators` | input | Pointer to a little-endian `u64` count |
| `cache` | output | Pointer to a [`PubkeyCache`](#type-pubkeycache) buffer |

### Returns

- `LANTERN_INVALID_OVERFLOW` (4) if the exact layout size exceeds `2^64 - 1`. This takes priority over insufficient capacity.
- `LANTERN_BUFFER_TOO_SMALL` (1) if the exact layout size fits in a `u64` and exceeds the accessible cache extent.
- `LANTERN_OK` (0) if the exact layout fits in the cache.

### Caller must

- Supply an 8-byte aligned, readable validator count and an independently accessible, 8-byte aligned, writable cache of at least 8 bytes. Both full spans fit the address space and are disjoint. Keep the cache disjoint from code, constants and the callee's stack.
- Put the actual accessible extent into the cache's first little-endian `u64`. The remaining bytes can have arbitrary values.
- Keep both buffers live throughout the call. Protect the count from conflicting writes and own the cache exclusively until publication. Supply the loaded text and applicable call and return state under the core ABI.
- Use the same validator count and preset for sizing and initialization. On overflow or a failed allocation, omit the optional cache. On success, publish the initialized value and keep its reserved bytes private until the corresponding entry or part is initialized.

### Function does

- Checks the complete `u64` count domain. The required capacity is the preset-specific `PUBKEY_ENTRIES` plus 152 bytes per validator, as in [`lantern_pubkey_cache_size`](#function-lantern_pubkey_cache_size).
- Holds the supplied extent in the successful output. Writes `Validator__mem` (128), `PUBKEY_ENTRIES` and the requested validator capacity in the fixed fields.
- Sets the signature table's used bytes to zero and its room to 32 MiB minus 16. Sets the SyncIndices valid flag and each reserved key entry's status to zero. Leaves inactive payload, unused room and any allocation tail unchanged.
- Reads only the public validator count and extent. Branches and access addresses depend on those values, the buffer pointers, the linked preset and the public control state.

### Function never

- Uses any pre-call cache bytes other than the extent. A failure leaves the full allocation, input and resources unchanged.
- Exposes reserved cache bytes, makes a call, acquires a resource, invokes the OS or retains a pointer.

### Effects

- A success initializes only the documented metadata and entry status words. The caller owns the initialized cache and controls its publication.
- Calls with disjoint caches can execute concurrently. The caller enforces exclusivity when preparing and publishing each cache.

### Limits

- Stack of its own is 8 bytes on x86-64 for the return address and zero bytes on ARM64 and RISC-V.
- The layout prefix is 33,558,624 bytes for mainnet and 33,554,784 bytes for minimal. The greatest representable capacities are 121,360,158,379,447,322 and 121,360,158,379,447,347 validator entries, respectively.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_pubkey_cache_init` and, in LX builds, `lx_lantern_<fork>_pubkey_cache_init`, with a leading underscore on macOS. The spelling inside each fork object is `lantern_pubkey_cache_init`.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `validators`, `cache`.

### Reference

- The [cache initializer](../../lean/Reference/LanternReference/PubkeyCacheInit.lean) uses the [checked cache sizer](../../lean/Reference/LanternReference/PubkeyCacheSize.lean) and the pinned EthLib [Validator description](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Containers/Misc.lean), [preset constants](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Preset.lean) and [checked arithmetic](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Uint64.lean).

### Proofs

- The `equal` theorem covers all three statuses, the exact byte writes and failure frame, the step bound, return and preserved modeled ABI state. The `publicTrace` and `controlTrace` theorems cover architectural data access and instruction PCs for two executions with the same public inputs. The `nonVacuity` theorem establishes admissibility at supported linked entry addresses. [x86-64 statement](../../tests/runner/lean/Registered/X86_64/lantern_pubkey_cache_init/Statement.lean), [ARM64 statement](../../tests/runner/lean/Registered/ARM64/lantern_pubkey_cache_init/Statement.lean), [RISC-V statement](../../tests/runner/lean/Registered/RISCV64/lantern_pubkey_cache_init/Statement.lean).
- The x86-64 theorem covers modeled System V return state and preserves XMM, MMX and MXCSR. The ARM64 theorem covers modeled AAPCS64 return state and preserves the vector registers and FPSR. The pinned models omit x87 control on x86-64 and FPCR on ARM64. The ABI harness exercises those controls during runtime checks.
- The RISC-V theorem uses LP64D return state and the pinned RV64GC Sail scalar execution, including the modeled floating-point register and control state. Linked ELF entry addresses use a `0x80000000` load bias into the Sail physical RAM window.
- The linked-image check binds initializer bytes, local branches, both fork dispatches, the external map wrapper call, fallback branches and publication order. The caller composition uses an explicit external map contract for a fresh, disjoint extent of the checked size that remains live through publication. The map wrapper implementation is outside that composition. [Linked-image check](../../tests/runner/check_pubkey_cache_init_linked.py), [caller composition](../../lean/Reference/LanternReference/PubkeyCacheInitCaller.lean).

### Test vectors

- The [direct generator](../../tests/generator/direct/pubkey_cache_init.py) derives expected statuses and byte writes from the pinned layout. It covers both presets, exact and oversized cache extents, one-byte shortages, zero entries, multiple iterations, unsigned overflow and sizes that used to wrap. The [runner](../../tests/runner/pubkey_cache_init.py) checks the complete output and surrounding sentinels with two initial byte values and exercises the target register and stack ABI.

## Function `lantern_attestation_memo`

process_attestation, with one get_base_reward_per_increment shared by the attestations of a block.

### Signature

```
lantern_attestation_memo(state, attestation, config, scratch, result, memo) -> status                (phase0 to fulu)
lantern_attestation_memo(state, attestation, config, scratch, result, memo, parent_slot) -> status   (gloas)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `attestation` | input | `Attestation` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |
| `memo` | state | u64: get_base_reward_per_increment of `state`, or 0 |
| `parent_slot` | input | u64: the slot of the parent block; gloas only |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, `LANTERN_INVALID_ATTESTATION`, `LANTERN_INVALID_OVERFLOW`, or the first failed check of the functions it calls.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.

### Caller must

- `memo` holds 0, or get_base_reward_per_increment of `state` as it is now.
- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Does what lantern_process_attestation does.
- Takes get_base_reward_per_increment(state) from `memo` when it is not 0; else computes it and stores it in `memo`.
- The operations of one block change no effective balance and no active validator of the current epoch, so the attestations of a block share one value.
- Checks the scratch and the room of `state` before any change to `state`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 304 bytes on x86-64 (return address included), 288 bytes on ARM64, 288 bytes on RISC-V; gloas: 336 bytes on x86-64, 320 bytes on ARM64, 320 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_attestation_memo`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Gloas: `parent_slot` is in x6 on ARM64 and a6 on RISC-V. On x86-64, `memo` points at two u64, the factor and then the address of `parent_slot`, so the arguments stay in six registers.
- Argument order: `state`, `attestation`, `config`, `scratch`, `result`, `memo`; gloas adds `parent_slot` last.

## Function `lantern_sig_find_indexed`

Looks up a signature check using the validator keys in the requested order.

### Signature

```
lantern_sig_find_indexed(table, query, indices, validators, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | [SigTable](#type-sigtable), through its used entries |
| `query` | input | u64 key count, 32-byte message, 96-byte signature (136 bytes total) |
| `indices` | input | array of `count` u64 indices |
| `validators` | input | validator records with a 128-byte stride and a 48-byte public key at offset zero |
| `out` | output | u64 answer |

### Returns

- `LANTERN_OK`. The answer is the first matching 0 or 1, or 2^64 − 1 for a miss.

### Caller must

- Supply 8-byte aligned, non-wrapping buffers and keep the output separate from all inputs.
- Establish all readable extents independently. The table has a 16-byte header followed by exactly `used` bytes of complete entries of `168 + 48 * keys` bytes each. Supply 136 bytes for the query, `8 * count` bytes for indices and `128 * slots` bytes for the validator array. Each index must be less than `slots`. Keep the inputs stable through return.
- The caller supplies public cache entries and public signature inputs. It owns the accuracy of any cached answer. A null cache bypasses the lookup.

### Function does

- Skip entries with a different key count or a validity word above one. Compare the message, signature and selected keys byte for byte in index order, including repeated indices. Ignore the stored message descriptor. Stop at the first known match.

### Function never

- Writes outside `out`, calls another function, performs an OS operation or retains a pointer.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.
- At most `9 * (used + 3)` modeled instructions.

### ABI

- Role: L0.
- Symbol: `lantern_sig_find_indexed`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `table`, `query`, `indices`, `validators`, `out`.

### Reference

- [ETHLIB word decoding and first-match lookup](../../lean/Reference/LanternReference/SigFindIndexed.lean), [guarded vectors](../../tests/generator/sig_find_indexed.py) and [linked caller checks](../../tests/runner/check_sig_find_indexed_linked.py).
- The [shared proof](../../lean/Proofs/LanternProofs/SigFindIndexed.lean) bounds the table walk and indexed comparisons. See the `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_sig_find_indexed/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_sig_find_indexed/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_sig_find_indexed/Statement.lean).

## Function `lantern_indexed_attestation_valid`

is_valid_indexed_attestation, with the sum of the keys from the key sums of a committee cache when it can.

### Signature

```
lantern_indexed_attestation_valid(state, indexed_attestation, cache, scratch, out, attestation, committees) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `indexed_attestation` | input | `IndexedAttestation` |
| `cache` | state | [`PubkeyCache`](#type-pubkeycache), or 0 |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | u64: 1 or 0 |
| `attestation` | input | `Attestation` of which `indexed_attestation` is get_indexed_attestation, or 0 |
| `committees` | state | [`CommitteeCache`](#type-committeecache), or 0 |

### Returns

- `LANTERN_OK`: `out` holds 1 or 0.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.
- `LANTERN_INVALID_VALIDATOR_INDEX`: an index names no validator of `state`.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Gives what lantern_is_valid_indexed_attestation gives.
- With `attestation`, `committees` and `cache` not 0, the sum of the keys may come from the key sums of `committees` (lantern_attestation_key_sum).
- With a cache covering every index, pack the count, signing root and signature into a 136-byte query. Call [lantern_sig_find_indexed](#function-lantern_sig_find_indexed) with the SigTable, query, indices, validator array and separate answer word. Propagate any error before reading the answer. Use a known answer directly and fall back to verification on a miss.
- Verifies a signature with `crypto_bls_verify` of asm-crypto.
- Verifies an aggregate signature with `crypto_bls_fast_aggregate_verify` of asm-crypto.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 400 bytes on x86-64 (return address included), 400 bytes on ARM64, 400 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_indexed_attestation_valid`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `indexed_attestation`, `cache`, `scratch`, `out`, `attestation`, `committees`.

## Function `lantern_attestation_key_sum`

The sum of the public keys of an attestation's attesting validators, from the key sums of a committee cache.

### Signature

```
lantern_attestation_key_sum(state, attestation, committees, cache, out, message, signature, scratch) -> found
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `attestation` | input | `Attestation` |
| `committees` | state | [`CommitteeCache`](#type-committeecache) |
| `cache` | state | [`PubkeyCache`](#type-pubkeycache) |
| `out` | output | asm-crypto `G1Point` |
| `message` | input | Bytes32: the signing root, for lantern_key_sum_make |
| `signature` | input | 96 bytes, for lantern_key_sum_make |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch), for lantern_key_sum_make |

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Before looking up a cache entry, obtain the attester seed with `lantern_get_seed`, then complete the key with [lantern_committee_key](#function-lantern_committee_key). Skip the lookup if either call fails.
- Returns 1 when `out` holds the sum, else 0.
- Takes the key sum of each committee of the attestation from its [`KeySum`](#type-keysum), making it with lantern_key_sum_make when it has status 0.
- For each committee: takes its key sum less the keys of the absent members when that takes fewer additions, else adds the keys of the present members.
- Uses the key sums only when they save at least `KEYSUM_MIN_SAVED` additions.
- Combines public keys with the `crypto_bls_g1_*` functions of asm-crypto.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 1072 bytes on x86-64 (return address included), 1040 bytes on ARM64, 1072 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_attestation_key_sum`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `attestation`, `committees`, `cache`, `out`, `message`, `signature`, `scratch`.

## Function `lantern_key_sum_make`

Makes the KeySum of a committee.

### Signature

```
lantern_key_sum_make(sum, members, count, validators, cache, message, signature, scratch) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `sum` | output | [`KeySum`](#type-keysum) |
| `members` | input | the u64 validator indices of the committee |
| `count` | input | u64: the members |
| `validators` | input | the validators of the state |
| `cache` | state | [`PubkeyCache`](#type-pubkeycache) |
| `message` | input | Bytes32 |
| `signature` | input | 96 bytes |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch); its last bytes take a list |

### Caller must

- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Returns 1 when the KeySum has status 1, 2 when it has status 2, and 0 when a callee fails.
- Apply [lantern_key_sum_scan](#function-lantern_key_sum_scan) in committee order. Reject indices outside the cache and matching invalid entries. Empty entries need a fill without a key read. Count misses, repeat over the same snapshot to list them, and after filling reject any remaining miss. These passes reuse temporary point storage before the sum starts.
- Members whose cache entries do not hold their keys: first calls crypto_bls_fast_aggregate_verify_cached of asm-crypto with them, `message` and `signature`, which fills their entries; its answer is not used.
- Then adds the members' keys with crypto_bls_g1_add of asm-crypto, in member order, from the point at infinity.
- Combines public keys with the `crypto_bls_g1_*` functions of asm-crypto.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 576 bytes on x86-64 (return address included), 560 bytes on ARM64, 576 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_key_sum_make`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `sum`, `members`, `count`, `validators`, `cache`, `message`, `signature`, `scratch`.

## Function `lantern_key_sum_scan`

Check one member of the committee scan against its cached public key.

### Signature

```
lantern_key_sum_scan(view, cached, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | The validator's 48-byte compressed public key |
| `cached` | input | First 56 bytes of the matching index's cache entry, a little-endian u64 status followed by a 48-byte compressed public key |
| `out` | output | Little-endian u64 effective cache status |

### Returns

- Returns `OK` (0). A missing or invalid key is a scan outcome.

### Caller must

- Supply public, 8-byte aligned, in-bounds buffers for the call. Lend both initialized inputs for reading and the disjoint output for exclusive writing.
- Resolve the member index against the validator and cache extents before calling. Treat an empty entry with uninitialized key bytes as missing without reading its key.

### Function does

- Write the cached status when all 48 key bytes agree, else write zero. Zero means the index needs a fill. A matching status of 1 means ready and a matching status of 2 means invalid.

### Function never

- Reads previous output, alters the inputs, retains pointers, calls another function or checks curve membership.

### Effects

- Writes one word without OS or resource effects.

### Limits

- Stack use is 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V.
- Takes 30 instructions on x86-64, 29 on ARM64 and 30 on RISC-V.

### ABI

- L0, local to each fork object. The section 6 pointer order is `view`, `cached`, `out`.

### Reference

- `Lantern.Reference.KeySumScan.ref` uses ETHLIB `BLSPubkey` equality. The theorem `members` relates a successful committee scan to the ordered list of missing indices.

### Proofs

- The `equal` statements cover the per-member check on [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_key_sum_scan/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_key_sum_scan/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_key_sum_scan/Statement.lean). The linked checks bind the count, list and post-fill loops of [lantern_key_sum_make](#function-lantern_key_sum_make).

## Function `lantern_committee_find`

The entry of a CommitteeCache for an epoch and a key.

### Signature

```
lantern_committee_find(entries, query, index) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `entries` | input | the rows of a [CommitteeCache](#type-committeecache) |
| `query` | input | 128 bytes with the fields below |
| `index` | output | u64 |

### Returns

- `LANTERN_OK` on every valid call.

### Caller must

- Supply aligned buffers. The 8-byte output must be separate from both inputs.
- Supply an independently established table extent of row count times stride bytes. The stride is a multiple of 8 and covers at least 120 bytes in every row of a nonempty table.
- Set the u64 words at offsets 0, 8 and 16 in `query` to 1, the requested epoch and the number of rows. Copy the 96 bytes from lantern_committee_key to offset 24. Set the u64 at offset 120 to the stride.
- The three callers scan the four cache entries with their list storage included in the stride.

### Function does

- Writes the first zero-based row index whose valid flag is 1 and whose epoch, seed, decision root and genesis validators root match, or `2^64 - 1` on a miss. The active validator count is not part of this comparison.
- The caller translates a matching index to an entry pointer and a miss to zero.

### Function never

- Calls another function.
- Writes outside `index`.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_committee_find`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `entries`, `query`, `index`.

## Function `lantern_committee_key`

Completes the shuffling key for an epoch in a CommitteeCache.

### Signature

```
lantern_committee_key(state, epoch, key) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | BeaconState prefix through the block roots |
| `epoch` | input | pointer to the requested u64 epoch |
| `key` | state | 96 bytes, beginning with the 32-byte attester seed |

### Returns

- `LANTERN_OK` on every valid call.

### Caller must

- Supply 8-byte aligned, non-wrapping ranges. The state prefix occupies `184 + 32 * SLOTS_PER_HISTORICAL_ROOT` bytes. Keep the key separate from both inputs.
- The three cache users call [lantern_get_seed](helpers.md#function-lantern_get_seed) with `DOMAIN_BEACON_ATTESTER` first. They use the future decision-root field to hold the domain type and the first 32 bytes of the key for the result. On failure they skip the cache lookup.

### Function does

- Preserve the seed, write the decision root at byte 32 and copy the state's genesis validators root to byte 64.
- Use slot zero for epochs below five. Otherwise use the last slot of epoch `epoch - 5`. Read the circular block root only for a slot before the state's slot and at most `SLOTS_PER_HISTORICAL_ROOT` slots behind it. Write a zero root otherwise.
- Check the epoch against the state's slot before scaling. Compare the slot difference with the history length. These checks prevent a far-future epoch from wrapping into history and retain valid roots near the u64 limit. All inputs are public.

### Function never

- Calls another function or makes an OS call.
- Writes outside the last 64 bytes of `key`.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_committee_key`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `epoch`, `key`.

### Reference

- [ETHLIB circular access and key layout](../../lean/Reference/LanternReference/CommitteeKey.lean). The slot distance uses the natural-number window of [lantern_get_block_root_at_slot](helpers.md#function-lantern_get_block_root_at_slot).
- [Boundary vectors](../../tests/generator/committee_key.py) and [linked seed and key calls](../../tests/runner/check_committee_key_linked.py).
- `equal` covers the seeded key, the two root fields, status and unchanged bytes. See the expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_committee_key/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_committee_key/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_committee_key/Statement.lean).

## Function `lantern_find_pubkey`

Find the first validator with a given public key.

### Signature

```
lantern_find_pubkey(table, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | pointer to the Validator table |
| `query` | input | pointer to a 48-byte public key followed by two little-endian u64 words (count and byte stride) |
| `out` | output | pointer to a little-endian u64 index |

### Returns

- Returns `LANTERN_OK` (0) whether the public key was found or missing.

### Caller must

- Supply a readable table and query and a writable output word for the call.
  Derive the query count and stride from the actual extent of the table.
  Keep the output separate from the code and the return address.
  Synchronize access through return. The public keys and layout are public.

### Function does

- Compares the leading 48 bytes of each row in order and stops at the first match.
  The Validator callers use a 128-byte stride.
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
  stride, a multiple of eight and at least 48 bytes for a nonempty table.
  The ranges fit in the address space and the output overlaps neither input.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_find_pubkey`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns the status in x0, rax or a0.
- Registers it changes on ARM64 are x0 and x9 to x12, on x86-64 rax, rdi, rcx and r8, and on RISC-V a0 and t0 to t3.
- Argument order: `table`, `query`, `out`.

### Reference

- [`FindPubkey.spec`](../../lean/Reference/LanternReference/FindPubkey.lean) uses the [shared first-match search](../../lean/Reference/LanternReference/PubkeyLookup.lean).
  The proof relates six word comparisons to equality on [ETHLIB BLSPubkey](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Cryptography/Bls/Types.lean).
  The table layout belongs to Lantern.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_find_pubkey/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_find_pubkey/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_find_pubkey/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace depends on the public key and table. The caller establishes the memory and lifetime conditions. The loader preserves the linked instructions and ISA profile.
- The [linked checks](../../tests/runner/check_pubkey_lookup_linked.py) cover each direct call and the three-pointer argument setup. [Vectors](../../tests/runner/pubkey_lookup.c) exercise empty tables, missing and duplicate public keys and differences at all 384 bit positions.

## Function `lantern_sync_indices`

lantern_find_pubkeys, with the SyncIndices of a PubkeyCache.

### Signature

```
lantern_sync_indices(state, pubkeys, out, table, cache) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `pubkeys` | input | `SYNC_COMMITTEE_SIZE` keys of 48 bytes |
| `out` | output | `SYNC_COMMITTEE_SIZE` u64 entries |
| `table` | scratch | the `table` of lantern_find_pubkeys |
| `cache` | state | [`PubkeyCache`](#type-pubkeycache), or 0 |

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- Returns what lantern_find_pubkeys returns, and `out` the same.
- With `cache` and its SyncIndices `valid`: when each index k names a validator of `state` whose pubkey is key k, byte for byte, `out` takes the SyncIndices, with no pass over the validators.
- That is lantern_find_pubkeys's `out`: the pubkeys of a state's validators are distinct (a deposit of a key that a validator has tops up that validator), so the one validator with key k is the first.
- Else lantern_find_pubkeys; when it returns 0 and `cache` is not 0, its `out` becomes the SyncIndices, `valid` 1.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.
- Time: with SyncIndices that hold, `SYNC_COMMITTEE_SIZE` compares of 48 bytes, not a pass over the validators.

### ABI

- Role: L0.
- Symbol: `lantern_sync_indices`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `pubkeys`, `out`, `table`, `cache`.

## Function `lantern_find_pubkeys`

all_pubkeys.index(pubkey) for each key of a sync committee.

### Signature

```
lantern_find_pubkeys(state, pubkeys, out, table) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `pubkeys` | input | `SYNC_COMMITTEE_SIZE` keys of 48 bytes |
| `out` | output | `SYNC_COMMITTEE_SIZE` u64 entries |
| `table` | scratch | `SYNC_TABLE_BYTES` bytes; on x86-64 3 more words after them |

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- Returns 0 when `out` holds, for each key, the first validator with that key; -1 when a key is missing.
- Makes one pass over the validators, with the distinct keys in a hash table at `table`.

### Function never

- Calls another function.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_find_pubkeys`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes, on ARM64, x86-64, RISC-V: x0, x4 to x7, x9 to x17; rax, rdi, r8 to r11, xmm0 to xmm5; a0, a4 to a7, t0 to t6.
- Argument order: `state`, `pubkeys`, `out`, `table`.

## Function `lantern_builder_find`

Find the first builder with a given public key.

### Signature

```
lantern_builder_find(table, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | pointer to the Builder table |
| `query` | input | pointer to a 48-byte public key followed by two little-endian u64 words (count and byte stride) |
| `out` | output | pointer to a little-endian u64 index |

### Returns

- Returns `LANTERN_OK` (0) whether the public key was found or missing.

### Caller must

- Supply a readable table and query and a writable output word for the call.
  Derive the query count and stride from the actual extent of the table.
  Keep the output separate from the code and the return address.
  Synchronize access through return. The public keys and layout are public.

### Function does

- Compares the leading 48 bytes of each row in order and stops at the first match.
  The Builder callers use a 96-byte stride.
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
  stride, a multiple of eight and at least 48 bytes for a nonempty table.
  The ranges fit in the address space and the output overlaps neither input.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_builder_find`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns the status in x0, rax or a0.
- Registers it changes on ARM64 are x0 and x9 to x12, on x86-64 rax, rdi, rcx and r8, and on RISC-V a0 and t0 to t3.
- Argument order: `table`, `query`, `out`.

### Reference

- [`BuilderFind.spec`](../../lean/Reference/LanternReference/BuilderFind.lean) uses the [shared first-match search](../../lean/Reference/LanternReference/PubkeyLookup.lean).
  The proof relates six word comparisons to equality on [ETHLIB BLSPubkey](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Cryptography/Bls/Types.lean).
  The table layout belongs to Lantern.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_builder_find/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_builder_find/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_builder_find/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace depends on the public key and table. The caller establishes the memory and lifetime conditions. The loader preserves the linked instructions and ISA profile.
- The [linked checks](../../tests/runner/check_pubkey_lookup_linked.py) cover each direct call and the three-pointer argument setup. [Vectors](../../tests/runner/pubkey_lookup.c) exercise empty tables, missing and duplicate public keys and differences at all 384 bit positions.

## Function `lantern_ptc_at`

The position of a slot in the payload timeliness committee window.

### Signature

```
lantern_ptc_at(query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `query` | input | four little-endian u64 words giving the state slot, requested slot, Gloas fork epoch and log2 slots per epoch |
| `out` | output | two little-endian u64 words giving the zero-based window position and rejection code |

### Returns

- Status 0. The rejection code is zero for a slot in the window. The caller uses the position to locate the committee in its own state.
- For a slot before Gloas or outside the window, the output is position zero and rejection code `LANTERN_INVALID_PTC_SLOT` (71). The caller handles this outcome before accessing any committee.

### Caller must

- Provide a readable 32-byte query and writable 16-byte output, disjoint, 8-byte aligned and within the address space.
- Supply the preset's log2 slots per epoch, 3 for minimal and 5 for mainnet.

### Function does

- Checks the requested epoch against the Gloas fork epoch. The window spans the previous, current and following epochs, in that order.
- Computes the requested slot's offset from the beginning of the window. At genesis the current epoch still occupies the middle of the window.

### Function never

- Calls another function or makes an OS call.
- Changes the query, reads the committee, or writes outside the output.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_ptc_at`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `query`, `out`.

### Reference

- [PtcAt](../../lean/Reference/LanternReference/PtcAt.lean) uses ETHLIB's `ptcWindowPosition` and proves the result for either preset.

## Function `lantern_append_pending_deposit`

Appends a PendingDeposit to a state.

### Signature

```
lantern_append_pending_deposit(state, deposit) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `deposit` | input | `PendingDeposit` |

### Caller must

- Supply an exclusively owned, well-formed Electra, Fulu or Gloas state with independently established accessible extent and an accurate size header. Each part starts at an aligned offset and fits before the next part. The live count must fit both the physical space and the fork's list type.
- Supply a separate readable 192-byte deposit in the field order of `PendingDeposit` in [types.inc](../../include/types.inc). Both pointers are eight-byte aligned. Neither region wraps or overlaps the stack. State writes must be separate from executable code. Keep the inputs stable throughout the call.
- Treat the selected fork, preset, addresses, counts and extents as public. No validation of the deposit signature occurs here.

### Function does

- Append one record after the last live entry, as in ETHLIB's `addPendingDeposit`. Keep all previous entries, the part offsets and every other state byte outside the new record and its count unchanged.
- Count complete 192-byte slots before `pending_partial_withdrawals`. Electra and Fulu cap this capacity at `PENDING_DEPOSITS_LIMIT`. Gloas uses a progressive list without this cap.

### Returns

- `LANTERN_OK` when a slot is available. The count increases by one.
- `LANTERN_BUFFER_TOO_SMALL` when there is no logical slot left. The state remains byte-for-byte unchanged. A larger allocation cannot increase the fork's type limit.

### Function never

- Moves a part, reads unused room or changes a byte on failure.
- Makes an OS call or retains a pointer.

### Limits

- The complete stack bound is 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_append_pending_deposit`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `deposit`.
- Both arguments are pointers. The status is returned in rax, x0 or a0.

### Reference

- The [Lean reference](../../lean/Reference/LanternReference/AppendPendingDeposit.lean) relates the appended SSZ record and the new count to ETHLIB’s `addPendingDeposit`. The caller establishes the state layout, access permissions and ownership, and controls preparation and invocation timing. The deposit, state contents, capacity decision and result are public.

### Proofs

- The expected `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_append_pending_deposit/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_append_pending_deposit/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_append_pending_deposit/Statement.lean) cover the count, copied bytes, failure rollback, memory access, termination, public traces and ABI return. The bounds are 210, 115 and 162 modeled steps respectively.
- The [linked checker](../../tests/runner/check_append_pending_deposit_linked.py) validates the selected preset and fork body, local branches and Electra calls from `lantern_apply_deposit` and `lantern_upgrade_to_electra`. The deposit request and excess balance paths write their own entries. RISC-V requires a readable two-byte fetch margin after the body. The [vectors](../../tests/generator/append_pending_deposit.py) check [ETHLIB behavior](../../tests/runner/lean/AppendPendingDepositVectors.lean) and [guarded binary execution](../../tests/runner/append_pending_deposit.c).

## Function `lantern_append_withdrawal`

Appends a Withdrawal to a Withdrawals value.

### Signature

```
lantern_append_withdrawal(withdrawals, index, validator_index, validator, amount) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `withdrawals` | state | `Withdrawals` value |
| `index` | input | u64 |
| `validator_index` | input | u64 |
| `validator` | input | `Validator` |
| `amount` | input | u64 |

### Caller must

- Supply a live, exclusively owned, eight-byte-aligned `withdrawals` list. Its public count at offset 16 is below the preset limit. The independently known extent includes the 24-byte header and one additional 48-byte row after the live rows.
- Supply eight-byte-aligned u64 inputs and a separate 128-byte `Validator` aligned to eight bytes. These inputs are readable, stable and disjoint from the entire list. The public index and count agree with the input bytes.

### Function does

- Returns `LANTERN_INVALID_OVERFLOW` without changing the list when `index` is the maximum u64.
- Otherwise returns `LANTERN_OK`, increments the count, zeros the four bytes following the address and leaves bytes outside the new row and count unchanged. On success it appends Withdrawal(index, validator_index, the execution address of `validator`'s withdrawal credentials, amount).

### Function never

- Calls another function.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.
- Uses at most 24 modeled instructions on x86-64, 23 on ARM64 and 58 on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_append_withdrawal`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `withdrawals`, `index`, `validator_index`, `validator`, `amount`.
- All five arguments are pointers. Returns status in rax, x0 or a0 respectively.

### Reference

- The [reference](../../lean/Reference/LanternReference/AppendWithdrawal.lean) uses [ETHLIB withdrawal append](../../lean/Reference/LanternReference/WithdrawalAppend.lean) with checked index arithmetic. All inputs and results are public. The caller controls preparation and invocation timing, keeps buffers valid and supplies the stated capacity.

### Proofs

- The expected `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_append_withdrawal/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_append_withdrawal/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_append_withdrawal/Statement.lean) cover the new row, count, overflow rollback, frame, traces and resource bounds.
- The [linked checker](../../tests/runner/check_withdrawal_append_linked.py) covers Capella through Gloas and checks direct calls, scalar argument spills and status branches. The [vectors](../../tests/generator/append_withdrawal.py) check [ETHLIB results](../../tests/runner/lean/AppendWithdrawalVectors.lean) and [guarded binary execution](../../tests/runner/append_withdrawal.c).

## Function `lantern_append_address_withdrawal`

Appends a Withdrawal with a given 20-byte address to a Withdrawals value.

### Signature

```
lantern_append_address_withdrawal(withdrawals, index, validator_index, address, amount) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `withdrawals` | state | `Withdrawals` value |
| `index` | input | u64 |
| `validator_index` | input | u64 |
| `address` | input | 20 bytes |
| `amount` | input | u64 |

### Caller must

- Supply a live, exclusively owned, eight-byte-aligned `withdrawals` list. Its public count at offset 16 is below the preset limit. The independently known extent includes the 24-byte header and one additional 48-byte row after the live rows.
- Supply eight-byte-aligned u64 inputs and a separate 128-byte `Validator` aligned to eight bytes. These inputs are readable, stable and disjoint from the entire list. The public index and count agree with the input bytes.

### Function does

- Returns `LANTERN_INVALID_OVERFLOW` without changing the list when `index` is the maximum u64.
- Otherwise returns `LANTERN_OK`, increments the count, zeros the four bytes following the address and leaves bytes outside the new row and count unchanged. On success it appends Withdrawal(index, validator_index, address, amount), with the 4 padding bytes after the address zero.

### Function never

- Calls another function.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.
- Uses at most 24 modeled instructions on x86-64, 23 on ARM64 and 58 on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_append_address_withdrawal`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `withdrawals`, `index`, `validator_index`, `address`, `amount`.
- All five arguments are pointers. Returns status in rax, x0 or a0 respectively.

### Reference

- The [reference](../../lean/Reference/LanternReference/AppendAddressWithdrawal.lean) uses [ETHLIB withdrawal append](../../lean/Reference/LanternReference/WithdrawalAppend.lean) with checked index arithmetic. All inputs and results are public. The caller controls preparation and invocation timing, keeps buffers valid and supplies the stated capacity.

### Proofs

- The expected `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_append_address_withdrawal/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_append_address_withdrawal/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_append_address_withdrawal/Statement.lean) cover the new row, count, overflow rollback, frame, traces and resource bounds.
- The [linked checker](../../tests/runner/check_withdrawal_append_linked.py) covers Capella through Gloas and checks direct calls, scalar argument spills and status branches. The [vectors](../../tests/generator/append_address_withdrawal.py) check [ETHLIB results](../../tests/runner/lean/AppendAddressWithdrawalVectors.lean) and [guarded binary execution](../../tests/runner/append_address_withdrawal.c).

## Function `lantern_concat_withdrawals`

The list all = prior + new, for get_balance_after_withdrawals.

### Signature

```
lantern_concat_withdrawals(prior, new, all) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `prior` | input | pointer to the first `Withdrawals` value |
| `new` | input | pointer to the second `Withdrawals` value |
| `all` | output | pointer to a fixed preset-sized `Withdrawals` buffer |

### Returns

- `LANTERN_OK` (unsigned u64 zero) on every admitted call.

### Caller must

- Supply 8-byte-aligned, non-wrapping ranges. Each input must be readable for its declared size. Its three little-endian u64 words give the byte size, the data offset (24), and the entry count. All 48-byte entries must fit. The inputs may overlap.
- The sum of the counts must fit the ETHLIB preset limit `MAX_WITHDRAWALS_PER_PAYLOAD` (16 on mainnet, 4 on minimal).
- Supply a separate output buffer of 792 bytes on mainnet or 216 bytes on minimal. The header and used entries must be writable. The output has no input capacity field.
- Supply a core ABI entry frame, with stack separate from borrowed data and code separate from writable data.

### Function does

- Sets the size to the preset buffer size, the data offset to 24 and the length to the sum of the input counts.
- Copies all 48 bytes of each entry in order, including padding. The decoded ETHLIB withdrawals are the array append used by the withdrawal sweeps. The unused tail is unchanged.
- The addresses and control flow depend only on public arguments and counts. The instruction bound is 18 plus 16 per entry on x86-64 and 16 plus 16 per entry on ARM64 and RISC-V.

### Function never

- Calls another function.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_concat_withdrawals`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It changes x0 and x9 through x14 on ARM64, rax, rcx, rdi and r8 on x86-64, and a0, a4, a5, t0, t1 and t2 on RISC-V.
- Argument order: `prior`, `new`, `all`.

## Function `lantern_all_zero`

Tests whether every byte in the input span is zero.

### Signature

```
lantern_all_zero(bytes, length, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `bytes` | input | `*length` bytes |
| `length` | input | pointer to one little-endian u64 |
| `out` | output | pointer to one little-endian u64 |

### Returns

- `LANTERN_OK` (unsigned u64 zero) for every admitted invocation. The eight output bytes encode 1 if every input byte is zero and 0 otherwise.

### Caller must

- Supply 8-byte-aligned pointers for all three arguments. The complete length word and the span of `*length` bytes must be readable, and the eight output bytes must be writable.
- Supply non-wrapping address ranges. The output range must be disjoint from both readable ranges. The two readable ranges may overlap. An empty span requires no readable byte and can share an address with either word.
- Supply a core ABI entry frame with the loaded image disjoint from the output and the stack separate from the borrowed ranges.
- Keep input memory stable throughout the call. Use the public lengths and addresses to prepare and schedule the invocation. Handle the result according to the permissions of the calling context.

### Function does

- Reads the length word once and reads every byte in ascending address order. A zero length reads no input byte and writes 1.
- Writes exactly the output word and preserves every other byte.
- Each load uses an address strictly inside the input range. If the inclusive last address is the largest 64-bit address, the final increment wraps the one-past cursor and the loop exits without using it for an access.
- Clears the temporary register holding the last loaded data byte on ARM64 and RISC-V, including for empty inputs.
- Computes the pinned EthLib predicate for every length. For 32 bytes it recognizes precisely `ZERO_HASH`. The Bellatrix merge callers use it on aligned runs of packed fields and combine its result with the lengths of variable fields.

### Function never

- Calls another function or makes an OS call.
- Keeps a pointer after it returns.
- Branches on an input byte or selects a memory address from its value.

### Limits

- The leaf uses 8 bytes of stack on x86-64 including the return address and 0 bytes on ARM64 and RISC-V.
- For `n = *length`, the return-delimited execution consumes `6n + 9` instructions on x86-64, `5n + 9` on ARM64 and `6n + 8` on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_all_zero` is local to its Bellatrix object.
- The core ABI passes `bytes`, `length`, and `out` in that order and returns the unsigned status.
- The leaf may change `rax`, `rdi`, `rsi` and arithmetic condition flags on x86-64, `x0`, `x1`, `x9`, `x10` and NZCV on ARM64, and `a0`, `a1`, `t0`, `t1` on RISC-V.

### Reference

The Lean contract uses the pinned EthLib operation `tailAllZero` starting at index zero for arbitrary input lengths. It proves that a zero 32-byte chunk is exactly `ZERO_HASH`, as used in the Bellatrix merge predicates. [Lean reference contract](../../lean/Reference/LanternReference/AllZero.lean), [EthLib predicate](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Cryptography/Bls/Compress.lean#L50), [ZERO_HASH](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Hash32.lean#L36), [Bellatrix merge predicates](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Transition/Execution.lean#L83)

The guarded vectors and the Bellatrix complete, block and enabled cases share one fixture generator. The Lean replay checks the leaf's unsigned status, full output word and preserved memory, including overlapping reads and empty aliases. It also evaluates the pinned predicate on the packed spans used by the Bellatrix predicates. The replay covers 4, 16 and 64 KiB page layouts. The native guard selects the host layout and checks the mapped code, page protections and ABI. [Vector generator](../../tests/generator/all_zero_vectors.py), [reference replay](../../tests/runner/all_zero_reference.sh)

### Proofs

The length word is public. The payload bytes are secret except where they share addresses with that word. The theorem `equal` establishes EthLib agreement, the write boundary, the modeled ABI and the instruction bound. The registered trace results compare actual instruction addresses and data accesses for two executions with the same public inputs. The output word discloses the predicate. Bellatrix uses that predicate on public consensus fields.

The RV64 proof uses the pinned scalar Sail board and models readable memory within its RAM window from `0x80000000` through `0xffffffff`. The linked-code check places each image in that window with a fixed address translation when needed and checks that the local branches retain their signed displacements. The x86-64 model omits x87 controls and the ARM64 model omits FPCR. The executable ABI tests check those registers separately. The linker check compares each scalar and LX leaf body with its ISA image.

Expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_all_zero/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_all_zero/Statement.lean), and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_all_zero/Statement.lean).

## Function `lantern_build_payload_header`

The ExecutionPayloadHeader of an execution payload, for lantern_process_execution_payload.

### Signature

```
lantern_build_payload_header(header, payload, scratch, size) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `header` | output | `ExecutionPayloadHeader` |
| `payload` | input | `ExecutionPayload` |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch), whose last `HEADER_ROOM` bytes hold `header` |
| `size` | input | u64: the size of `scratch` |

### Returns

- `LANTERN_OK`: `header` holds the header.
- The statuses of ssz_hash_tree_root of asm-ssz.

### Caller must

- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Copies the fixed fields and writes transactions_root and withdrawals_root (from capella) as hash_tree_root of their lists.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_build_payload_header`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- ARM64 and RISC-V take `payload`, `scratch` and `size` from the registers of lantern_process_execution_payload: x25, x23, x27; s7, s5, s9. x86-64 takes them in rsi, rdx and rcx.
- It saves the callee saved registers it uses.
- Argument order: `header`, `payload`, `scratch`, `size`.

## Function `lantern_check_header_signature`

Checks the signature of a signed block header of a proposer slashing.

### Signature

```
lantern_check_header_signature(locals) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `locals` | state | the locals of lantern_process_proposer_slashing: +8 epoch, +16 domain type, +24 domain, +56 the signing root as a ByteList |

### Returns

- 0: the signature holds.
- `LANTERN_INVALID_PROPOSER_SLASHING`: it does not.
- The statuses of lantern_get_domain and lantern_compute_signing_root.

### Function does

- Checks the signature of the signed header by the proposer with DOMAIN_BEACON_PROPOSER at the header's epoch, through lantern_verify_root_signature.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 32 bytes on x86-64 (return address included), 32 bytes on ARM64, 32 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_check_header_signature`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the signed header in x25, rsi, s7; the proposer in x24, r15, s6; the state in x19, rbx, s1; the scratch in x22, r13, s4.
- Argument order: `locals`.

## Function `lantern_randao_step`

process_randao, with or without the check of the reveal's signature.

### Signature

```
lantern_randao_step(state, body, config, scratch, result, skip) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `body` | input | `BeaconBlockBody` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |
| `skip` | input | u64 in a register: 1 for block production with `skip_randao_verification`, else 0 |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, `LANTERN_INVALID_VALIDATOR_INDEX` or `LANTERN_INVALID_RANDAO_REVEAL`.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- With `skip` 0: does what process_randao does.
- With `skip` 1: makes no check of the reveal's signature, and mixes the reveal in as process_randao does.
- Checks the scratch and the room of `state` before any change to `state`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 272 bytes on x86-64 (return address included), 272 bytes on ARM64, 272 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_randao_step`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `body`, `config`, `scratch`, `result`, `skip`.

## Function `lantern_sort_u64`

Sort validator indices in place. Payload attestations can include repeated indices.

### Signature

```
lantern_sort_u64(entries, count) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `entries` | state | Array of `n` little-endian u64 words |
| `count` | input | One little-endian u64 word containing `n` |

### Returns

Returns `OK` after sorting.

### Caller must

- Supply borrowed eight-byte-aligned buffers with the indicated extents, disjoint from each other. The input and state are public. The entries may have arbitrary values.

### Function does

- Sort the entries by unsigned value in ascending order using heapsort. Preserve every occurrence, including duplicates.
- Leave an empty or singleton array unchanged.

### Function never

- Changes the count, touches an entry beyond the declared range, calls another function or the OS, or retains a pointer.

### Effects

Only the in-place permutation.

### Limits

- Stack use is eight bytes on x86-64 including the return address and zero on ARM64 and RISC-V.
- A conservative instruction bound is `128 * (n+1) * (n+1)`. Sifting descends at most one heap height per root.

### ABI

- Role L0. The local symbol `lantern_sort_u64` takes two pointers in signature order under the section 6 core ABI.

### Reference

[SortU64](../../lean/Reference/LanternReference/SortU64.lean) uses the unsigned sort in ETHLIB's [payload attestation indexing](../../lean/Imports/ethlib/EthLib/Consensus/PayloadTimeliness.lean) and [sortedSet](../../lean/Imports/ethlib/EthLib/Consensus/Accessors.lean). Removing duplicates is a separate step in the latter.

### Proofs

- `equal` covers sorting with multiplicities, the state frame, status, ABI, access and control traces, effects and bounds. The expected statements are [X86_64](../../tests/runner/lean/Registered/X86_64/lantern_sort_u64/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_sort_u64/Statement.lean), [RISCV64](../../tests/runner/lean/Registered/RISCV64/lantern_sort_u64/Statement.lean).

## Function `lantern_validator_room`

The fewest free entries in the validator lists of a state.

### Signature

```
lantern_validator_room(query, entries) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `query` | input | Five little-endian (start offset, current count, end offset) triples of u64 |
| `entries` | output | u64 |

### Returns

- `LANTERN_OK` on all valid calls.

### Caller must

- Provide disjoint 8-byte aligned regions of 120 readable bytes for the query and 8 writable bytes for the output. The fields and result are public.
- Copy the triples for validators, balances, previous epoch participation, current epoch participation and inactivity scores, in that order. Use the state length for a final list without a successor.
- Each start is at most its end and the entries fit at strides of 128, 8, 1, 1 and 8 bytes respectively.
- For Phase 0 repeat the validator triple in the last three positions.

### Function does

- Writes the fewest additional whole entries that fit in the five lists. The Phase 0 padding cannot lower the minimum for the two actual lists.

### Function never

- Calls another function.
- Writes outside the output word.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_validator_room`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `query`, `entries`.

### Reference

- [ValidatorRoom](../../lean/Reference/LanternReference/ValidatorRoom.lean) relates the free count to the ETHLIB validator registry and the portable list strides.

## Function `lantern_verify_root_signature`

Verifies a BLS signature over a signing root.

### Signature

```
lantern_verify_root_signature(pubkey, signature, root, scratch) -> (status, valid)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `pubkey` | input | 48 bytes |
| `signature` | input | 96 bytes |
| `root` | state | 56 bytes, 8-aligned: the last 32 hold the root; the first 24 become a ByteList header |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |

### Returns

- The status of crypto_bls_verify of asm-crypto.

### Caller must

- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Writes a ByteList header in the first 24 bytes of `root` and calls crypto_bls_verify with it.
- Returns the status, then 1 when the signature holds, else 0.
- Verifies a signature with `crypto_bls_verify` of asm-crypto.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 32 bytes on x86-64 (return address included), 32 bytes on ARM64, 32 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_verify_root_signature`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns two values: x0, rax or a0, then x1, rdx or a1.
- Argument order: `pubkey`, `signature`, `root`, `scratch`.

## Function `lantern_block_sigs`

Before process_block, the signature checks of the block's attestations at once on the pool, into the PubkeyCache's SigTable.

### Signature

```
lantern_block_sigs(state, block, config, scratch) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState`: the state process_block takes |
| `block` | input | `BeaconBlock` |
| `config` | input | `Config` |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |

### Returns

- `LANTERN_OK`, always.

### Function does

- With a PubkeyCache at `CONFIG_PUBKEY_CACHE`, a StateCache whose `pool` has workers, and 2 or more attestations in the block: else nothing.
- Keeps at the end of `scratch` a [`BlockSigs`](#type-blocksigs) record, the job scratches, a pair of each entry and an IndexedAttestation of each attestation, sized by its bits; and leaves the front, of `LANTERN_SCRATCH_FIXED` bytes at least, to its callees.
- For each attestation, in block order: lantern_get_indexed_attestation; with some indices, each below the cache's count and the state's validators, and room in the SigTable for its entry: lantern_block_sig_keys, then lantern_block_sig_entry into the next entry. An attestation where a step fails gets no entry.
- With 2 or more entries: sorts the pairs by the keys of their entries, most first (an insertion sort, which keeps the order of equal ones), sets `next` to 0, then lantern_shell_pool_run of the lower of the entries and the jobs (the workers + 1, at most `BLOCK_SIG_JOBS`) jobs of lantern_block_sig_job.
- Each check of process_block then reads the SigTable (lantern_indexed_attestation_valid): an entry answers only a check of the same keys, message and signature, so every result is the one of a check of its own.
- Gives `scratch` its `size` back.

### Function never

- Makes an OS call other than through lantern_shell_pool_run.
- Changes `state` or `block`.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 208 bytes on x86-64 (return address included), 208 bytes on ARM64, 208 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_block_sigs`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `block`, `config`, `scratch`.

## Function `lantern_block_sig_keys`

Fills the PubkeyCache entries of some indices that do not hold their keys, so that later checks only read them.

### Signature

```
lantern_block_sig_keys(keys, indices, count, cache) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `keys` | input | key i: the 48 bytes at `keys` + 128 i: the pubkeys of a state's validators |
| `indices` | input | u64 each |
| `count` | input | u64 |
| `cache` | state | [`PubkeyCache`](#type-pubkeycache) |

### Returns

- 0: each entry holds its key.
- The status of crypto_bls_key_cache_fill when it is not 0.

### Caller must

- Pass indices below the cache's count.

### Function does

- For each index whose entry has status 0 or another key: crypto_bls_key_cache_fill of asm-crypto of that one index.
- So afterwards each index's entry has a status other than 0 and the same key: crypto_bls_fast_aggregate_verify_cached of those indices writes no entry, and calls of it may run at once.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_block_sig_keys`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `keys`, `indices`, `count`, `cache`.

## Function `lantern_block_sig_entry`

The SigEntry of the check that is_valid_indexed_attestation makes of an indexed attestation.

### Signature

```
lantern_block_sig_entry(state, indexed_attestation, entry, scratch) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `indexed_attestation` | input | `IndexedAttestation` |
| `entry` | output | [`SigEntry`](#type-sigentry) with room for its keys |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |

### Returns

- `LANTERN_OK`: `entry` is written.
- The statuses of lantern_get_domain and lantern_compute_signing_root.

### Caller must

- Pass indices that name validators of `state`.

### Function does

- Its message: compute_signing_root of the data under get_domain(state, `DOMAIN_BEACON_ATTESTER`, data.target.epoch).
- Its keys: the pubkeys of the state's validators of the attesting indices, in order; its signature: the indexed attestation's; `valid` `SIG_UNKNOWN`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 144 bytes on ARM64, 144 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_block_sig_entry`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `indexed_attestation`, `entry`, `scratch`.

## Function `lantern_block_sig_job`

A job of lantern_block_sigs: the checks of its share of the block's entries.

### Signature

```
lantern_block_sig_job(record, index)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `record` | state | [`BlockSigs`](#type-blocksigs) |
| `index` | input | u64 in a register: the job |

### Function does

- Takes pairs j from `next` (an atomic add of 1: `ldaxr` and `stlxr` on ARM64, `lock xadd` on x86-64, `amoadd.d` on RISC-V) while j is below `count`, so each pair goes to one job and a job that ends early takes more. For each: crypto_bls_fast_aggregate_verify_cached of asm-crypto of the keys of its IndexedAttestation's indices, the entry's message and signature, with the record's PubkeyCache and the job's own scratch, into the entry's `valid`.
- Reads the cache only: lantern_block_sig_keys filled each entry it reads.

### Function never

- Makes an OS call.
- Writes outside the `valid` of the entries it takes, `next` and its scratch.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_block_sig_job`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- A ShellJob function (shell.md): its status is not read.
- Argument order: `record`, `index`.

## Type `PubkeyCache`

The checked public key of each validator index: asm-crypto's [`BlsKeyCache`](https://github.com/bitminetech/asm-crypto/blob/160e3959870a236ec4affc7b8c9d89bd58dbb77e/docs/reference/bls-signatures.md#type-blskeycache), whose keys are a state's validators' pubkeys.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | size | u64 | Actual accessible extent in bytes |
| 8 | key_stride | u64 | 128-byte in-memory Validator stride |
| 16 | offset | u64 | Byte offset of the key entries |
| 24 | count | u64 | Number of reserved key entries |
| 32 | signatures | SigTable | Fixed-capacity region of 32 MiB |
| 33,554,464 | sync | SyncIndices | Valid flag, preset-sized index storage and alignment padding |
| 33,558,624 mainnet, 33,554,784 minimal | entries | BlsKeyCache entries | 152 bytes per entry, with an 8-byte status at offset zero |

### Rules

- `key_stride` is `Validator__mem`; `offset` is `PUBKEY_ENTRIES`; `count` is the number of validator indices it holds.
- Between its fixed fields and its entries, at `PUBKEY_SIGS` (`CRYPTO_BLS_CACHE_FIXED`), a [`SigTable`](#type-sigtable) of `SIG_TABLE_BYTES` (32 MiB: the entries of a block of 8 attestations of every committee of a slot, about 1.8 MB each at 1.2M validators, and a step's gossip): asm-crypto reads only the fixed fields and the entries.
- After the SigTable, at `PUBKEY_SYNC`, `PUBKEY_SYNC_BYTES` bytes of SyncIndices: a u64 `valid` (1 when they hold indices), then `SYNC_COMMITTEE_SIZE` u64 validator indices: the last indices lantern_sync_indices found. Then, at `PUBKEY_ENTRIES`, the entries.
- Only crypto_bls_fast_aggregate_verify_cached writes its entries, after lantern_pubkey_cache_init empties them.
- A zero entry status makes its key and affine point inactive. A zero signature-table used count and a zero sync valid flag make those payloads inactive. The inactive bytes and unused tail are reserved storage.
- An entry answers only for the key of its 48 bytes, so one cache serves states of any chain.

## Type `BlockSigs`

The record of the jobs of lantern_block_sigs, at the end of its scratch.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `table` | u64 | The SigTable |
| 8 | `jobs` | u64 | The jobs n |
| 16 | `keys` | u64 | The pubkey of the state's first validator: key i at + 128 i |
| 24 | `cache` | u64 | The PubkeyCache |
| 32 | `count` | u64 | The entries |
| 40 | `pairs` | u64 | The address of the pairs: (entry, IndexedAttestation) of each entry, 16 bytes each, most keys first |
| 48 | `next` | u64 | The next pair a job takes: a counter the jobs add 1 to atomically |
| 56 | `scratch` | n x `BLOCK_SIG_SCRATCH` bytes | A scratch of each job |

## Type `SigTable`

Checked signatures: entries of the result of a BLS signature check with its whole inputs, which a check of the same inputs takes in place of a pairing.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `used` | u64 | Bytes of its entries |
| 8 | `room` | u64 | Bytes it has for entries |
| 16 | `entries` | [`SigEntry`](#type-sigentry) back to back | |

### Rules

- At `PUBKEY_SIGS` of a [`PubkeyCache`](#type-pubkeycache), `SIG_TABLE_BYTES` bytes in all.
- An entry answers a check only when its keys, its message and its signature are those of the check, byte for byte, and its `valid` is 0 or 1: the answer is then the check's result, since `crypto_bls_verify` and the other checks of asm-crypto are functions of those bytes.
- lantern_app_sigs empties it before the actions of each step and fills it; the checks of the step read it.
- lantern_block_sigs adds the entries of a block's attestations before process_block, and lantern_state_transition gives `used` back after it.

## Type `SigEntry`

One checked signature of a `SigTable`.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `valid` | u64 | 1 or 0, the check's result; `SIG_UNKNOWN` (2) while not checked |
| 8 | `keys` | u64 | The keys k |
| 16 | `message` | ByteList | A header of 24 bytes (56, 24, 32), then the 32 bytes of the message: a signing root |
| 72 | `signature` | BLSSignature | 96 bytes |
| 168 | `key` | BLSPubkey x k | The keys, 48 bytes each |

### Rules

- 168 + 48 k bytes; `SIG_ENTRY_ONE` (216) for one key.

## Type `CommitteeCache`

The shuffled active validators of a few epochs, from states of one chain.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the buffer, this field included |
| 8 | `validators` | u64 | The active validators an entry holds at most |
| 16 | `next` | u64 | The entry the next new shuffling takes |
| 24 | `entries` | [`CommitteeEntry`](#type-committeeentry) × `COMMITTEE_CACHE_ENTRIES` | Each followed by its list: an `IndexList` of 24 + 8 * `validators` bytes |
| after the entries | `key_sums` | `KEYSUM_BLOCK_BYTES` × `COMMITTEE_CACHE_ENTRIES` | Block i: the [`KeySum`](#type-keysum) of each committee of entry i |

### Rules

- The caller keeps the states of one chain on a cache: states that only the state transition changed, from one anchor.
- A block holds `SLOTS_PER_EPOCH` * `MAX_COMMITTEES_PER_SLOT` sums of `KeySum__mem` (152) bytes. Sum k is that of committee k of the epoch: index (slot % SLOTS_PER_EPOCH) * committees_per_slot + committee index, as in compute_committee.
- A new shuffling in an entry sets each `status` of its block to 0.

## Type `CommitteeEntry`

One epoch's shuffling in a `CommitteeCache`.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `valid` | u64 | 1 when it holds a shuffling |
| 8 | `epoch` | u64 | The epoch |
| 16 | `count` | u64 | The epoch's active validators |
| 24 | `seed` | Bytes32 | get_seed of the epoch with DOMAIN_BEACON_ATTESTER |
| 56 | `decision_root` | Bytes32 | The decision root of the epoch |
| 88 | `genesis_validators_root` | Bytes32 | Of the state |
| 120 | (padding) | u64 | Up to `CommitteeEntry__mem` |

### Rules

- `CommitteeEntry__mem` (128) bytes, then its list.

## Type `KeySum`

The sum of one committee's public keys in a `CommitteeCache`.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `status` | u64 | 0 not made; 1 made; 2 it cannot be made |
| 8 | `point` | asm-crypto `G1Point` | With status 1: the sum of the members' public keys |

### Rules

- Status 1: the point is crypto_bls_g1_add of the members' keys, in member order, from the point at infinity. Each key is the point of its `PubkeyCache` entry, of status 1 and of the 48 bytes of the validator's pubkey.
- Status 2: a member's index is at or past the `PubkeyCache` count, or its entry has status 2 and the 48 bytes of its pubkey.
- A sum holds for each state that finds the entry: the members are active in the entry's epoch, so each was in the registry at the decision root, and a validator's pubkey never changes.

## Type `ExpectedWithdrawals`

The withdrawals of a payload, with the entries they used up.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `processed_partial_withdrawals_count` | u64 | Pending partial withdrawals used |
| 8 | `processed_sweep_withdrawals_count` | u64 | Validators swept |
| 16 | `withdrawals` | `Withdrawals` value | Its own size, PartRef and entries |
| 40 + MAX_WITHDRAWALS_PER_PAYLOAD * `Withdrawal__mem` | `processed_builder_withdrawals_count` | u64 | Gloas only: builder pending withdrawals used |
| 48 + MAX_WITHDRAWALS_PER_PAYLOAD * `Withdrawal__mem` | `processed_builders_sweep_count` | u64 | Gloas only: builders swept |

### Rules

- Before gloas: 16 + 24 + MAX_WITHDRAWALS_PER_PAYLOAD * `Withdrawal__mem` bytes.
- Gloas: 16 more bytes, for the two builder counts after `withdrawals`.

## Type `WithdrawalsSweep`

The tuple (withdrawals, withdrawal_index, processed_count) of the spec.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `withdrawal_index` | u64 | The next withdrawal index |
| 8 | `processed_count` | u64 | Entries used |
| 16 | `withdrawals` | `Withdrawals` value | Its own size, PartRef and entries |

### Rules

- 16 + 24 + MAX_WITHDRAWALS_PER_PAYLOAD * `Withdrawal__mem` bytes.

## Type `BlobParameters`

An epoch and the blob limit from it.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `epoch` | u64 | First epoch of the limit |
| 8 | `max_blobs_per_block` | u64 | The limit |

## Test vectors

- consensus-spec-tests v1.7.0-beta.5, `tests/<preset>/<fork>/operations/<handler>/` of each fork, for mainnet and minimal.
  - File: `mainnet.tar.gz` and `minimal.tar.gz` of the release, with the SHA-256 in tests/generator/generate.py.
  - Cases with `bls_setting` 2 were made with signature checks turned off. `runner-<preset>` skips them; `runner-<preset>-bls-off` runs only them, with the three asm-crypto signature checks replaced by tests/runner/bls_off.c as in the spec's test mode.
- Each runner process keeps one `PubkeyCache` sized by a successful lantern_pubkey_cache_size call for 4096 validators, named at `CONFIG_PUBKEY_CACHE` of every call's config; `runner-<preset>-bls-off` names none, as the spec's tests with signatures off check no key.
- Each runner process keeps one `CommitteeCache` of lantern_committee_cache_size(4096); the config of every call names it at `CONFIG_COMMITTEE_CACHE`, and lantern_committee_cache_init empties it before each case, so the states of one case are those of one chain.

- Gloas pending builder balance [direct vectors](../../tests/generator/direct/pending_builder_balance.txt) cover both presets, read-only aliasing, exact maximum, and overflow in either loop. The [Lean vector check](../../tests/generator/direct/pending_builder_balance.lean) runs the pinned EthLib accessor and the proof reference.

## Results

<!-- CI generates the tick table for each function here. -->

### `lantern_process_block`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_process_block_header`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_process_withdrawals`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_get_expected_withdrawals`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_pending_partial_withdrawals`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_validators_sweep_withdrawals`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_balance_after_withdrawals`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_apply_withdrawals`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_update_next_withdrawal_index`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_update_pending_partial_withdrawals`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_update_next_withdrawal_validator_index`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_is_fully_withdrawable_validator`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_is_partially_withdrawable_validator`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_has_eth1_withdrawal_credential`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_has_execution_withdrawal_credential`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_is_eligible_for_partial_withdrawals`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_pending_balance_to_withdraw`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_process_execution_payload`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_is_merge_transition_complete`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_is_merge_transition_block`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_is_execution_enabled`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_blob_parameters`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_kzg_commitment_to_versioned_hash`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_compute_time_at_slot`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_process_randao`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_process_eth1_data`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_process_operations`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_process_deposit`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_apply_deposit`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_process_proposer_slashing`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_process_attester_slashing`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_process_attestation`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_process_voluntary_exit`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_process_bls_to_execution_change`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_process_deposit_request`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_process_withdrawal_request`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_process_consolidation_request`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_is_valid_switch_to_compounding_request`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_switch_to_compounding_validator`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_queue_excess_active_balance`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_compute_consolidation_epoch_and_update_churn`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_process_sync_aggregate`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_slash_validator`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_is_slashable_attestation_data`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_is_valid_indexed_attestation`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_committee_indices`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_committee_count_per_slot`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_compute_committee`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_beacon_committee`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_attesting_indices`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_get_indexed_attestation`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_attestation_participation_flag_indices`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_beacon_proposer_index`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_set_bit_count`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_xor`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_committee_cache_size`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_committee_cache_init`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_pubkey_cache_size`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_pubkey_cache_init`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_attestation_memo`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_sig_find_indexed`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_indexed_attestation_valid`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_attestation_key_sum`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_key_sum_make`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_key_sum_scan`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_committee_find`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_committee_key`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_find_pubkey`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_sync_indices`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_find_pubkeys`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_append_pending_deposit`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_append_withdrawal`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_concat_withdrawals`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_all_zero`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_build_payload_header`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_check_header_signature`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_randao_step`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_sort_u64`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_validator_room`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_verify_root_signature`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_block_sigs`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_block_sig_keys`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_block_sig_entry`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_block_sig_job`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |
