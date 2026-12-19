# Epoch processing

Every epoch step, for every fork.

## Contents

### Functions

- [`lantern_process_justification_and_finalization`](#function-lantern_process_justification_and_finalization): justifies and finalizes checkpoints.
- [`lantern_get_matching_source_attestations`](#function-lantern_get_matching_source_attestations): the pending attestations of an epoch.
- [`lantern_get_matching_target_attestations`](#function-lantern_get_matching_target_attestations): those that vote for the epoch's target.
- [`lantern_get_matching_head_attestations`](#function-lantern_get_matching_head_attestations): those that also vote for the head.
- [`lantern_get_unslashed_attesting_indices`](#function-lantern_get_unslashed_attesting_indices): the unslashed validators of a set of pending attestations.
- [`lantern_get_attesting_balance`](#function-lantern_get_attesting_balance): their total effective balance.
- [`lantern_weigh_justification_and_finalization`](#function-lantern_weigh_justification_and_finalization): the checkpoint updates for given target balances.
- [`lantern_process_inactivity_updates`](#function-lantern_process_inactivity_updates): updates inactivity scores.
- [`lantern_process_rewards_and_penalties`](#function-lantern_process_rewards_and_penalties): applies the rewards and penalties of the previous epoch.
- [`lantern_get_flag_index_deltas`](#function-lantern_get_flag_index_deltas): the rewards and penalties of one participation flag.
- [`lantern_get_inactivity_penalty_deltas`](#function-lantern_get_inactivity_penalty_deltas): the inactivity penalties.
- [`lantern_get_proposer_reward`](#function-lantern_get_proposer_reward): the proposer's share of an attester's base reward.
- [`lantern_get_attestation_component_deltas`](#function-lantern_get_attestation_component_deltas): the deltas of one set of matching attestations.
- [`lantern_get_source_deltas`](#function-lantern_get_source_deltas): the deltas of the source votes.
- [`lantern_get_target_deltas`](#function-lantern_get_target_deltas): the deltas of the target votes.
- [`lantern_get_head_deltas`](#function-lantern_get_head_deltas): the deltas of the head votes.
- [`lantern_get_inclusion_delay_deltas`](#function-lantern_get_inclusion_delay_deltas): the rewards for early inclusion.
- [`lantern_get_attestation_deltas`](#function-lantern_get_attestation_deltas): all of phase0's attestation deltas.
- [`lantern_process_registry_updates`](#function-lantern_process_registry_updates): queues, ejects and activates validators.
- [`lantern_process_slashings`](#function-lantern_process_slashings): applies the correlated slashing penalties.
- [`lantern_process_eth1_data_reset`](#function-lantern_process_eth1_data_reset): clears the eth1 votes at the end of a voting period.
- [`lantern_process_pending_consolidations`](#function-lantern_process_pending_consolidations): moves balances of finished consolidations.
- [`lantern_process_effective_balance_updates`](#function-lantern_process_effective_balance_updates): updates effective balances with hysteresis.
- [`lantern_process_slashings_reset`](#function-lantern_process_slashings_reset): clears the next slashings entry.
- [`lantern_process_randao_mixes_reset`](#function-lantern_process_randao_mixes_reset): carries the RANDAO mix into the next epoch.
- [`lantern_process_historical_roots_update`](#function-lantern_process_historical_roots_update): appends a historical batch root.
- [`lantern_process_historical_summaries_update`](#function-lantern_process_historical_summaries_update): appends a historical summary.
- [`lantern_process_participation_flag_updates`](#function-lantern_process_participation_flag_updates): rotates the participation flags.
- [`lantern_process_participation_record_updates`](#function-lantern_process_participation_record_updates): rotates the pending attestations.
- [`lantern_initiate_validator_exit`](#function-lantern_initiate_validator_exit): starts the exit of a validator.
- [`lantern_get_validator_churn_limit`](#function-lantern_get_validator_churn_limit): the validators that may activate or exit in an epoch.
- [`lantern_get_validator_activation_churn_limit`](#function-lantern_get_validator_activation_churn_limit): the validators that may activate in a deneb epoch.
- [`lantern_compute_exit_epoch_and_update_churn`](#function-lantern_compute_exit_epoch_and_update_churn): the exit epoch for a balance, and the churn update.
- [`lantern_get_balance_churn_limit`](#function-lantern_get_balance_churn_limit): the balance churn limit.
- [`lantern_get_activation_exit_churn_limit`](#function-lantern_get_activation_exit_churn_limit): the churn limit of activations and exits.
- [`lantern_get_consolidation_churn_limit`](#function-lantern_get_consolidation_churn_limit): the churn limit of consolidations.
- [`lantern_get_exit_churn_limit`](#function-lantern_get_exit_churn_limit): the larger of MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA and the total active balance // CHURN_LIMIT_QUOTIENT_GLOAS, rounded down to EFFECTIVE_BALANCE_INCREMENT.
- [`lantern_get_activation_churn_limit`](#function-lantern_get_activation_churn_limit): lantern_get_exit_churn_limit, at most MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.
- [`lantern_process_pending_deposits`](#function-lantern_process_pending_deposits): applies the pending deposits that the churn allows.
- [`lantern_apply_pending_deposit`](#function-lantern_apply_pending_deposit): credits a deposit, or adds a validator for it.
- [`lantern_is_valid_deposit_signature`](#function-lantern_is_valid_deposit_signature): checks the proof of possession of a deposit.
- [`lantern_add_validator_to_registry`](#function-lantern_add_validator_to_registry): appends a new validator.
- [`lantern_get_validator_from_deposit`](#function-lantern_get_validator_from_deposit): the validator record of a deposit.
- [`lantern_get_index_for_new_validator`](#function-lantern_get_index_for_new_validator): the index of the next validator.
- [`lantern_set_or_append_list`](#function-lantern_set_or_append_list): sets or appends a list entry of the state.
- [`lantern_process_sync_committee_updates`](#function-lantern_process_sync_committee_updates): rotates the sync committees.
- [`lantern_get_next_sync_committee`](#function-lantern_get_next_sync_committee): the next sync committee.
- [`lantern_get_next_sync_committee_indices`](#function-lantern_get_next_sync_committee_indices): the members of the next sync committee.
- [`lantern_process_proposer_lookahead`](#function-lantern_process_proposer_lookahead): shifts the proposer lookahead by an epoch.
- [`lantern_process_builder_pending_payments`](#function-lantern_process_builder_pending_payments): moves the payments of the previous epoch whose weight reaches the quorum to the builder pending withdrawals, then shifts the payments by an epoch.
- [`lantern_get_builder_payment_quorum_threshold`](#function-lantern_get_builder_payment_quorum_threshold): the total active balance // SLOTS_PER_EPOCH * BUILDER_PAYMENT_THRESHOLD_NUMERATOR // BUILDER_PAYMENT_THRESHOLD_DENOMINATOR.
- [`lantern_process_ptc_window`](#function-lantern_process_ptc_window): shifts state.ptc_window by one epoch and fills its last epoch with lantern_compute_ptc of each slot.
- [`lantern_process_epoch`](#function-lantern_process_epoch): every epoch step, in spec order.
- [`lantern_add_deltas`](#function-lantern_add_deltas): adds the entries of one list to those of another.
- [`lantern_record_room`](#function-lantern_record_room): whether previous_epoch_attestations can take the current ones.
- [`lantern_zero_deltas`](#function-lantern_zero_deltas): sets the count of an output IndexList and zeros its entries.

### Types

- [`PartSpec`](#type-partspec): where a list of the state is.

## Spec

- Document: [consensus-specs v1.7.0-beta.5](https://github.com/ethereum/consensus-specs/tree/36888ee87b0faa6ad7804b017a0184e8e6e6a1c6/specs), each function at its definition in the fork of its object (include/forks.inc).
- Section: Epoch processing of `beacon-chain.md` in phase0, altair, bellatrix, capella, electra and fulu, and the electra helpers it calls.
- A list of matching attestations is an [`IndexList`](helpers.md#type-indexlist) of the offsets of PendingAttestation values from the start of the state, in the order of the state's list.
- The phase0 functions that read pending attestations take S(k) plus 24 + 8 * MAX_ATTESTATIONS * SLOTS_PER_EPOCH bytes, the matching attestations of one epoch, at the end of their scratch.

## Function `lantern_process_justification_and_finalization`

Does nothing in the first two epochs; else weighs the target balances of the previous and current epochs.

### Signature

```
lantern_process_justification_and_finalization(state, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, or the failed check of lantern_get_block_root.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) whose parts have the room named under Limits.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Phase0: the target balances are lantern_get_attesting_balance of lantern_get_matching_target_attestations of each epoch.
- Altair and later: the total balances of the unslashed participating indices of the timely target flag.
- Altair and later: one pass over the validators sums the total active balance and both target balances, with get_unslashed_participating_indices, get_total_active_balance and get_total_balance inline; each sum is at least EFFECTIVE_BALANCE_INCREMENT, as in get_total_balance.
- Checks the scratch, and the room of each list it may append to, before it changes `state`; when either is short, returns `LANTERN_BUFFER_TOO_SMALL` with `state` unchanged.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 144 bytes on ARM64, 144 bytes on RISC-V.
- Scratch: S(3).
- Phase0: scratch S(6) and the matching attestations.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_justification_and_finalization` in the object of every fork, with `_` before it on macOS; `lantern_process_justification_and_finalization` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `config`, `scratch`, `result`.

## Function `lantern_get_matching_source_attestations`

On phase0, return the state-relative byte offsets of the current or previous epoch's
pending attestations in list order. At genesis both epochs are zero and the current list wins.
The leaf checks the epoch and capacity before writing. It advances by each record's size
to account for variable-length aggregation bits.

### Signature

```
lantern_get_matching_source_attestations(state, epoch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `epoch` | input | u64 |
| `out` | output | `IndexList` of offsets of PendingAttestation values |

### Returns

- `LANTERN_OK`: `out` retains its capacity and holds the offset 24, the count, and the ordered u64 offsets.
- `LANTERN_INVALID_PARTICIPATION_EPOCH`: epoch is neither the previous nor the current epoch.
- `LANTERN_BUFFER_TOO_SMALL`: `out` has no room for the list's entries. Both errors leave the entire output unchanged. An invalid epoch takes precedence.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with in-range part references and aligned, size-prefixed pending attestations.
- All pointers are 8-byte aligned. The output is disjoint from both inputs and its initialized size word gives the available capacity of at least 8 bytes.

### Function does

- Validate the queried epoch against ETHLIB's current and previous epochs.
- For a selected list of length `n`, require `24 + 8*n` bytes of capacity. On success write the list header and the state-relative offset of each pending attestation, leaving spare capacity untouched.

### Effects

Both inputs are read-only. The slot, queried epoch, list headers, record sizes and output capacity are public. There are no callees.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_matching_source_attestations` in the object of phase0, with `_` before it on macOS; `lantern_get_matching_source_attestations` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `epoch`, `out`.

### Reference

The [contract](../../lean/Reference/LanternReference/GetMatchingSourceAttestations.lean) and
[shared proof](../../lean/Proofs/LanternProofs/GetMatchingSourceAttestations.lean) relate the ordered offsets to
[ETHLIB getMatchingSourceAttestations](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Transition/EpochJustification.lean)
for every Phase 0 state with the input slot and pending lists. Each referenced record includes its packed committee bits, attestation data, inclusion delay and proposer index.

### Proofs

- The expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_get_matching_source_attestations/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_get_matching_source_attestations/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_get_matching_source_attestations/Statement.lean) cover both Phase 0 presets.
- The [linked checker](../../tests/runner/check_get_matching_source_attestations_linked.py) verifies the bytes, argument setup, call destinations and status checks in all four calling functions.
- The [generator](../../tests/generator/get_matching_source_attestations.py) supplies 512 cases to the [ETHLIB runner](../../tests/runner/get_matching_source_attestations_reference.sh) and [binary harness](../../tests/runner/get_matching_source_attestations.c).

### Performance

Ten alternating pairs after warmup on AMD EPYC 4345P core 12, Linux x86-64 mainnet Phase 0, measured nanoseconds per call using `CLOCK_MONOTONIC_RAW`. Record sizes cycle from 176 to 424 bytes in eight-byte increments. Each sample checks status, count and every returned offset.

| List | Calls per sample | Previous median (range) | Leaf median (range) |
|---|---|---|---|
| Empty current | 2,000,000 | 4.068 (4.045–4.079) | 0.970 (0.965–0.975) |
| 16 current | 100,000 | 8.150 (8.063–8.287) | 6.108 (6.044–6.253) |
| 1,024 current | 1,600 | 2871.100 (2853.617–2877.543) | 2864.112 (2852.190–2877.418) |
| 1,024 previous | 1,600 | 2877.465 (2873.442–2882.829) | 2865.459 (2856.886–2880.794) |

## Function `lantern_get_matching_target_attestations`

On phase0, return state-relative offsets in source order for pending attestations whose
target root matches the block root at the start of the queried epoch. At genesis the
current list wins. A single pass compares up to four public 64-bit words per record.

### Signature

```
lantern_get_matching_target_attestations(state, epoch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `epoch` | input | u64 |
| `out` | output | `IndexList` of offsets of PendingAttestation values |

### Returns

- `LANTERN_OK`: `out` retains its capacity and holds the offset 24, the count, and the ordered u64 offsets.
- `LANTERN_INVALID_PARTICIPATION_EPOCH`: epoch is neither the previous nor the current epoch.
- `LANTERN_BUFFER_TOO_SMALL`: `out` has no room for the list's entries. Capacity is checked against the full source list before filtering.
- `LANTERN_INVALID_BLOCK_ROOT_SLOT` when a nonempty list requires a root at the state slot.
- `LANTERN_INVALID_OVERFLOW` when adding the historical window to an earlier start slot overflows u64.

Errors leave the entire output unchanged. Checks run in order of epoch, capacity, slot and overflow.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with in-range part references and aligned, size-prefixed pending attestations.
- All pointers are 8-byte aligned. The output is disjoint from both inputs and its initialized size word gives the available capacity of at least 8 bytes.

### Function does

- Validate the queried epoch against ETHLIB's current and previous epochs.
- For a selected list of length `n`, require `24 + 8*n` bytes of capacity. On success write the list header and the state-relative offset of each matching pending attestation, leaving spare capacity untouched.
- Skip the root lookup when the list is empty. Otherwise use the first slot modulo the length of the historical root ring.

### Effects

Both inputs are read-only. The slot, queried epoch, list headers, record sizes, target roots, block roots and output capacity are public. There are no callees.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_matching_target_attestations` in the object of phase0, with `_` before it on macOS; `lantern_get_matching_target_attestations` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `epoch`, `out`.

### Reference

The [contract](../../lean/Reference/LanternReference/GetMatchingTargetAttestations.lean) and
[shared proof](../../lean/Proofs/LanternProofs/GetMatchingTargetAttestations.lean) relate the ordered offsets to
[ETHLIB getMatchingTargetAttestations](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Transition/EpochJustification.lean)
for every Phase 0 state with the input slot, circular block roots and pending lists. Each referenced record includes its packed committee bits, attestation data, inclusion delay and proposer index.

### Proofs

- The expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_get_matching_target_attestations/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_get_matching_target_attestations/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_get_matching_target_attestations/Statement.lean) cover both Phase 0 presets.
- The [linked checker](../../tests/runner/check_get_matching_target_attestations_linked.py) verifies the bytes, argument setup, call destinations and status checks at seven call sites across five functions.
- The [generator](../../tests/generator/get_matching_target_attestations.py) supplies 1,024 cases to the [ETHLIB runner](../../tests/runner/get_matching_target_attestations_reference.sh) and [binary harness](../../tests/runner/get_matching_target_attestations.c).

### Performance

Ten alternating pairs after warmup on AMD EPYC 4345P core 12, Linux x86-64 mainnet Phase 0, measured nanoseconds per call using `CLOCK_MONOTONIC_RAW`. Record sizes cycle from 176 to 424 bytes in eight-byte increments. Each sample checks status, count and every returned offset.

| List | Calls per sample | Previous median (range) | Leaf median (range) |
|---|---|---|---|
| Empty current | 2,000,000 | 1.802 (1.791–2.606) | 1.030 (0.998–1.097) |
| 16 current, all match | 100,000 | 18.323 (18.314–18.388) | 14.494 (14.222–14.556) |
| 1,024 current, all match | 1,600 | 3645.963 (3640.760–3653.258) | 3035.890 (2710.386–3042.997) |
| 1,024 previous, alternating matches | 1,600 | 3637.460 (3632.920–3643.171) | 2611.905 (2608.959–2615.152) |

## Function `lantern_get_matching_head_attestations`

On phase0, return the offsets of matching target attestations whose beacon block
root matches the block root at the attestation slot. Keep the original order and
skip the head lookup for records that fail the target test.

### Signature

```
lantern_get_matching_head_attestations(state, epoch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `epoch` | input | u64 |
| `out` | output | `IndexList` of offsets of PendingAttestation values |

### Returns

- `LANTERN_OK`: `out` retains its capacity and holds the offset 24, the count, and the ordered u64 offsets.
- `LANTERN_INVALID_PARTICIPATION_EPOCH`: epoch is neither the previous nor the current epoch.
- `LANTERN_BUFFER_TOO_SMALL`: `out` has no room for the list's entries. Capacity is checked against the full source list before filtering.
- `LANTERN_INVALID_BLOCK_ROOT_SLOT` when a required root is at or after the state slot or older than the historical window.
- `LANTERN_INVALID_OVERFLOW` when adding the historical window to an earlier start slot overflows u64.

Check the epoch and room first. A nonempty list needs the epoch root, then each target match needs its own head root in source order. For each root, reject a slot at or after the state slot before testing for overflow and then the lower bound. Discard output on failure. An error during filtering may leave earlier offsets in the entries area. The header changes only on success.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with in-range part references and aligned, size-prefixed pending attestations.
- All pointers are 8-byte aligned. The output is disjoint from both inputs and its initialized size word gives the available capacity of at least 8 bytes.

### Function does

- Validate the queried epoch against ETHLIB's current and previous epochs.
- For a selected list of length `n`, require `24 + 8*n` bytes of capacity. On success write the list header and the state-relative offset of each matching head attestation, leaving spare capacity untouched.
- Skip the root lookup when the list is empty. Otherwise use each requested slot modulo the length of the historical root ring. Compare each root as four little-endian words.

### Effects

Both inputs are read-only. The slot, queried epoch, list headers, record sizes, attestation slots, beacon block roots, target roots, block roots and output capacity are public. There are no callees.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_matching_head_attestations` in the object of phase0, with `_` before it on macOS; `lantern_get_matching_head_attestations` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `epoch`, `out`.

### Reference

The [contract](../../lean/Reference/LanternReference/GetMatchingHeadAttestations.lean) and
[shared proof](../../lean/Proofs/LanternProofs/GetMatchingHeadAttestations.lean) relate the ordered offsets to
[ETHLIB getMatchingHeadAttestations](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Transition/EpochJustification.lean)
for every Phase 0 state with the input slot, circular block roots and pending lists. Each referenced record includes its packed committee bits, attestation data, inclusion delay and proposer index.

### Proofs

- The expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_get_matching_head_attestations/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_get_matching_head_attestations/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_get_matching_head_attestations/Statement.lean) cover both Phase 0 presets.
- The [linked checker](../../tests/runner/check_get_matching_head_attestations_linked.py) verifies the bytes, argument setup, call destinations and status checks in all three calling functions.
- The [generator](../../tests/generator/get_matching_head_attestations.py) supplies 1,536 cases to the [ETHLIB runner](../../tests/runner/get_matching_head_attestations_reference.sh) and [binary harness](../../tests/runner/get_matching_head_attestations.c).

### Performance

Ten alternating pairs after warmup on AMD EPYC 4345P core 12, Linux x86-64 mainnet Phase 0, measured nanoseconds per call using `CLOCK_MONOTONIC_RAW`. Record sizes cycle from 176 to 424 bytes in eight-byte increments. Each sample checks status, count and every returned offset.

| List | Calls per sample | Previous median (range) | Leaf median (range) |
|---|---|---|---|
| Empty current | 2,000,000 | 3.533 (3.510–3.548) | 1.836 (1.778–1.907) |
| 16 current, all match | 100,000 | 69.946 (69.389–71.194) | 40.479 (40.099–42.224) |
| 1,024 current, all match | 1,600 | 6202.568 (6194.378–6212.105) | 3588.606 (3576.727–3615.657) |
| 1,024 previous, alternating target matches | 1,600 | 4715.209 (4710.757–4734.081) | 3409.301 (3405.356–3414.274) |

## Function `lantern_get_unslashed_attesting_indices`

The union of the attesting indices of the attestations, without slashed validators, in ascending order.

### Signature

```
lantern_get_unslashed_attesting_indices(state, attestations, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `attestations` | input | `IndexList` of offsets of PendingAttestation values |
| `scratch` | scratch | `Scratch` |
| `out` | output | `IndexList` with room for every validator |

### Returns

- `LANTERN_OK`: `out` holds the indices.
- `LANTERN_INVALID_ATTESTATION`: an attestation has fewer aggregation bits than its committee.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` or `out` is short.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) whose parts have the room named under Limits.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 128 bytes on x86-64 (return address included), 128 bytes on ARM64, 112 bytes on RISC-V.
- Scratch: S(5).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_unslashed_attesting_indices` in the object of phase0, with `_` before it on macOS; `lantern_get_unslashed_attesting_indices` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `attestations`, `scratch`, `out`.

## Function `lantern_get_attesting_balance`

lantern_get_total_balance of the unslashed attesting indices of the attestations.

### Signature

```
lantern_get_attesting_balance(state, attestations, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `attestations` | input | [`IndexList`](helpers.md#type-indexlist) of offsets of PendingAttestation values |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`: `out` holds the balance.
- The statuses of lantern_get_unslashed_attesting_indices.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) whose parts have the room named under Limits.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.
- Scratch: S(6).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_attesting_balance` in the object of phase0, with `_` before it on macOS; `lantern_get_attesting_balance` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `attestations`, `scratch`, `out`.

## Function `lantern_weigh_justification_and_finalization`

Shifts the justification bits, justifies the previous or current epoch when its target balance is two thirds of the total, and finalizes by the four spec rules.

### Signature

```
lantern_weigh_justification_and_finalization(state, total_active_balance, previous_epoch_target_balance, current_epoch_target_balance, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `total_active_balance` | input | u64 |
| `previous_epoch_target_balance` | input | u64 |
| `current_epoch_target_balance` | input | u64 |
| `result` | output | `Result` |

### Returns

- Returns `LANTERN_OK` with `LANTERN_VALID` in `result` on success.
- Returns `LANTERN_OK` with `LANTERN_INVALID_OVERFLOW` for checked arithmetic overflow or `LANTERN_INVALID_BLOCK_ROOT_SLOT` for an unavailable epoch root. Either error leaves the state unchanged.

### Caller must

- Supply a valid `BeaconState` for the selected fork and preset. The state and result must be separate from one another and from the three balance inputs. All pointers must be eight-byte aligned.

### Function does

- Checks twice the total balance against three times each target balance. For each qualifying epoch, checks the start slot against the historical window before selecting its root.
- Shifts the four justification bits, clears their padding and moves the old current checkpoint to the previous checkpoint. If both epochs qualify, the current epoch supplies the new current checkpoint.
- Evaluates the four finalization rules in order using the original checkpoints and the updated bits. The last matching rule determines the finalized checkpoint.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_weigh_justification_and_finalization` in the object of every fork, with `_` before it on macOS; `lantern_weigh_justification_and_finalization` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `total_active_balance`, `previous_epoch_target_balance`, `current_epoch_target_balance`, `result`.

## Function `lantern_process_inactivity_updates`

After the genesis epoch, lower each eligible validator’s score by one for timely, unslashed target participation in the previous epoch. Otherwise add INACTIVITY_SCORE_BIAS. Outside an inactivity leak, also lower each eligible score by INACTIVITY_SCORE_RECOVERY_RATE. Both reductions stop at zero.

### Signature

```
lantern_process_inactivity_updates(state, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID` on success or `LANTERN_INVALID_OVERFLOW` for an invalid finality delay or score overflow.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) whose parts have the room named under Limits.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.
- Pass disjoint, eight-byte-aligned buffers. The participation flags and inactivity scores each have one entry per validator.

### Function does

- Check S(3) before touching state or result. On a short buffer, leave both unchanged.
- Leave scratch unchanged. At genesis, return a valid result without updating scores.
- Visit validators in order. Use the previous participation flags and the matching inactivity scores in the state. Update only eligible scores.
- Check the finality delay when there is an eligible validator. On an invalid delay or a bias addition that overflows, report the arithmetic error in the result. Earlier updates remain in state. The failing score and all later scores stay unchanged.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), zero on ARM64 and RISC-V.
- Scratch: S(3).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_inactivity_updates` in the object of altair to gloas, with `_` before it on macOS; `lantern_process_inactivity_updates` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `config`, `scratch`, `result`.

## Function `lantern_process_rewards_and_penalties`

In each epoch after the first, computes the deltas of the three flags and of inactivity, then applies each.

### Signature

```
lantern_process_rewards_and_penalties(state, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) whose parts have the room named under Limits.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Phase0: increases each balance by its reward and then decreases it by its penalty of lantern_get_attestation_deltas.
- Altair and later: runs get_flag_index_deltas and get_inactivity_penalty_deltas inline, in two passes over the validators.
- Pass 1 sums the effective balances of the validators active in the current epoch, and for each flag those of the validators active in the previous epoch, not slashed, with the flag in previous_epoch_participation; each sum is at least EFFECTIVE_BALANCE_INCREMENT, as in get_total_balance.
- Pass 2 changes the balance of each eligible validator: each flag's reward or penalty in flag order, then the inactivity penalty. Each delta changes only its own validator's balance, so this gives the balances of the spec's loops.
- A flag's reward is base_reward * (weight * unslashed_participating_increments) // (active_increments * WEIGHT_DENOMINATOR): the product of get_flag_index_deltas, since u64 multiplication is associative.
- Checks the scratch, and the room of each list it may append to, before it changes `state`; when either is short, returns `LANTERN_BUFFER_TOO_SMALL` with `state` unchanged.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 208 bytes on x86-64 (return address included), 144 bytes on ARM64, 144 bytes on RISC-V.
- Scratch: S(11).
- Phase0: scratch S(13) and the matching attestations.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_rewards_and_penalties` in the object of every fork, with `_` before it on macOS; `lantern_process_rewards_and_penalties` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `config`, `scratch`, `result`.

## Function `lantern_get_flag_index_deltas`

The rewards and penalties of each validator for flag_index in the previous epoch.

### Signature

```
lantern_get_flag_index_deltas(state, flag_index, scratch, rewards, penalties) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `flag_index` | input | u64, below 3 |
| `scratch` | scratch | `Scratch` |
| `rewards` | output | [`IndexList`](helpers.md#type-indexlist) of one entry per validator |
| `penalties` | output | [`IndexList`](helpers.md#type-indexlist) of one entry per validator |

### Returns

- `LANTERN_OK`: the outputs hold the deltas.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short, or an output has room for fewer entries than there are validators.
- A `LANTERN_INVALID_*` code: a spec check of a callee failed.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) whose parts have the room named under Limits.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 208 bytes on x86-64 (return address included), 208 bytes on ARM64, 208 bytes on RISC-V.
- Scratch: S(3).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_flag_index_deltas` in the object of altair to gloas, with `_` before it on macOS; `lantern_get_flag_index_deltas` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `flag_index`, `scratch`, `rewards`, `penalties`.

## Function `lantern_get_inactivity_penalty_deltas`

The inactivity penalty of each eligible validator that missed the previous target; rewards are 0.

### Signature

```
lantern_get_inactivity_penalty_deltas(state, config, scratch, rewards, penalties) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `config` | input | `Config` |
| `scratch` | scratch | `Scratch` |
| `rewards` | output | [`IndexList`](helpers.md#type-indexlist) of one entry per validator |
| `penalties` | output | [`IndexList`](helpers.md#type-indexlist) of one entry per validator |

### Returns

- `LANTERN_OK`: the outputs hold the deltas.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short, or an output has room for fewer entries than there are validators.
- A `LANTERN_INVALID_*` code: a spec check of a callee failed.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) whose parts have the room named under Limits.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Phase0: in an inactivity leak, each eligible validator pays BASE_REWARDS_PER_EPOCH base rewards minus a proposer reward, and one that is no unslashed target attester also its effective balance times the finality delay // INACTIVITY_PENALTY_QUOTIENT.
- The quotient is INACTIVITY_PENALTY_QUOTIENT in phase0, _ALTAIR in altair, and _BELLATRIX from bellatrix on.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 160 bytes on ARM64, 160 bytes on RISC-V.
- Scratch: S(3).
- Phase0: scratch S(7) and the matching attestations.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_inactivity_penalty_deltas` in the object of every fork, with `_` before it on macOS; `lantern_get_inactivity_penalty_deltas` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `config`, `scratch`, `rewards`, `penalties`.

## Function `lantern_get_proposer_reward`

lantern_get_base_reward of the attester // PROPOSER_REWARD_QUOTIENT.

### Signature

```
lantern_get_proposer_reward(state, attesting_index, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `attesting_index` | input | u64 |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | u64 |

### Returns

- On `LANTERN_OK`, `out` holds the Phase 0 base reward divided by 8, rounded down.
- The function returns `LANTERN_BUFFER_TOO_SMALL` if the scratch capacity is below `32 + 8 * validator_count` bytes.
- With sufficient scratch, it returns `LANTERN_INVALID_OVERFLOW` if the active balance sum exceeds the range of a u64.
- Both errors preserve the output.

### Caller must

- Supply a valid Phase 0 `BeaconState` with every PartRef in range and an attesting index below the validator count. The selected effective balance multiplied by 64 must fit in a u64.
- Align all four pointers to 8 bytes. Keep scratch and output disjoint from each other and from both inputs. Store the capacity in bytes in the scratch header.

### Function does

- Calls [`lantern_get_base_reward`](helpers.md#function-lantern_get_base_reward) for the attesting validator. It propagates any failure and writes the quotient only on success.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- The function uses 32 bytes of stack on each ISA, including the x86-64 return address. Including callees, the bounds are 216 bytes on x86-64, 160 bytes on ARM64 and 224 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_proposer_reward` in the object of phase0, with `_` before it on macOS; `lantern_get_proposer_reward` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `attesting_index`, `scratch`, `out`.

## Function `lantern_get_attestation_component_deltas`

For each eligible validator: a reward when it is an unslashed attester of the attestations, else a penalty of its base reward.

### Signature

```
lantern_get_attestation_component_deltas(state, attestations, scratch, rewards, penalties) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `attestations` | input | [`IndexList`](helpers.md#type-indexlist) of offsets of PendingAttestation values |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `rewards` | output | [`IndexList`](helpers.md#type-indexlist) of one entry per validator |
| `penalties` | output | [`IndexList`](helpers.md#type-indexlist) of one entry per validator |

### Returns

- `LANTERN_OK`: `rewards` and `penalties` hold one entry per validator.
- `LANTERN_INVALID_OVERFLOW`: a sum leaves the u64 range.
- The statuses of lantern_get_unslashed_attesting_indices and lantern_get_eligible_validator_indices.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) whose parts have the room named under Limits.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Rewards the full base reward in an inactivity leak, else base_reward * (attesting balance // increment) // (total balance // increment).
- Computes the base reward of each validator from one total active balance, the value the spec's cached get_base_reward reads.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 144 bytes on ARM64, 144 bytes on RISC-V.
- Scratch: S(7).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_attestation_component_deltas` in the object of phase0, with `_` before it on macOS; `lantern_get_attestation_component_deltas` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `attestations`, `scratch`, `rewards`, `penalties`.

## Function `lantern_get_source_deltas`

lantern_get_attestation_component_deltas of the matching source attestations of the previous epoch.

### Signature

```
lantern_get_source_deltas(state, scratch, rewards, penalties) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `rewards` | output | [`IndexList`](helpers.md#type-indexlist) of one entry per validator |
| `penalties` | output | [`IndexList`](helpers.md#type-indexlist) of one entry per validator |

### Returns

- `LANTERN_OK`: `rewards` and `penalties` hold one entry per validator.
- The statuses of lantern_get_matching_source_attestations and lantern_get_attestation_component_deltas.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) whose parts have the room named under Limits.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.
- Scratch: S(7) and the matching attestations.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_source_deltas` in the object of phase0, with `_` before it on macOS; `lantern_get_source_deltas` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `scratch`, `rewards`, `penalties`.

## Function `lantern_get_target_deltas`

lantern_get_attestation_component_deltas of the matching target attestations of the previous epoch.

### Signature

```
lantern_get_target_deltas(state, scratch, rewards, penalties) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `rewards` | output | [`IndexList`](helpers.md#type-indexlist) of one entry per validator |
| `penalties` | output | [`IndexList`](helpers.md#type-indexlist) of one entry per validator |

### Returns

- `LANTERN_OK`: `rewards` and `penalties` hold one entry per validator.
- The statuses of lantern_get_matching_target_attestations and lantern_get_attestation_component_deltas.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) whose parts have the room named under Limits.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.
- Scratch: S(7) and the matching attestations.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_target_deltas` in the object of phase0, with `_` before it on macOS; `lantern_get_target_deltas` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `scratch`, `rewards`, `penalties`.

## Function `lantern_get_head_deltas`

lantern_get_attestation_component_deltas of the matching head attestations of the previous epoch.

### Signature

```
lantern_get_head_deltas(state, scratch, rewards, penalties) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `rewards` | output | [`IndexList`](helpers.md#type-indexlist) of one entry per validator |
| `penalties` | output | [`IndexList`](helpers.md#type-indexlist) of one entry per validator |

### Returns

- `LANTERN_OK`: `rewards` and `penalties` hold one entry per validator.
- The statuses of lantern_get_matching_head_attestations and lantern_get_attestation_component_deltas.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) whose parts have the room named under Limits.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.
- Scratch: S(7) and the matching attestations.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_head_deltas` in the object of phase0, with `_` before it on macOS; `lantern_get_head_deltas` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `scratch`, `rewards`, `penalties`.

## Function `lantern_get_inclusion_delay_deltas`

For each unslashed source attester: its earliest attestation gives the proposer a proposer reward and the attester the rest of its base reward // the inclusion delay.

### Signature

```
lantern_get_inclusion_delay_deltas(state, scratch, rewards, penalties) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `rewards` | output | [`IndexList`](helpers.md#type-indexlist) of one entry per validator |
| `penalties` | output | [`IndexList`](helpers.md#type-indexlist) of one entry per validator |

### Returns

- `LANTERN_OK`: `rewards` holds the rewards; `penalties` is all zero.
- `LANTERN_INVALID_OVERFLOW`: a sum leaves the u64 range, or an inclusion delay is 0.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) whose parts have the room named under Limits.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Of the attestations with the smallest delay, takes the first in list order, as the spec's min does.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 160 bytes on ARM64, 160 bytes on RISC-V.
- Scratch: S(9) and the matching attestations.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_inclusion_delay_deltas` in the object of phase0, with `_` before it on macOS; `lantern_get_inclusion_delay_deltas` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `scratch`, `rewards`, `penalties`.

## Function `lantern_get_attestation_deltas`

The sums of the source, target, head and inclusion delay rewards, and of the source, target, head and inactivity penalties.

### Signature

```
lantern_get_attestation_deltas(state, config, scratch, rewards, penalties) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `rewards` | output | [`IndexList`](helpers.md#type-indexlist) of one entry per validator |
| `penalties` | output | [`IndexList`](helpers.md#type-indexlist) of one entry per validator |

### Returns

- `LANTERN_OK`: `rewards` and `penalties` hold the sums.
- `LANTERN_INVALID_OVERFLOW`: a sum leaves the u64 range.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) whose parts have the room named under Limits.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.
- Scratch: S(11) and the matching attestations.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_attestation_deltas` in the object of phase0, with `_` before it on macOS; `lantern_get_attestation_deltas` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `config`, `scratch`, `rewards`, `penalties`.

## Function `lantern_process_registry_updates`

For each validator: queues it for activation, or ejects it when active with an effective balance at most EJECTION_BALANCE, or activates it when eligible.

### Signature

```
lantern_process_registry_updates(state, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, or the failed check of lantern_initiate_validator_exit.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) whose parts have the room named under Limits.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Before electra: queues and ejects in one pass over the validators, then activates the queue in order of (activation_eligibility_epoch, index), up to lantern_get_validator_churn_limit.
- Electra and later: activates each eligible validator.
- Checks the scratch, and the room of each list it may append to, before it changes `state`; when either is short, returns `LANTERN_BUFFER_TOO_SMALL` with `state` unchanged.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 144 bytes on ARM64, 144 bytes on RISC-V.
- Scratch: S(1).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_registry_updates` in the object of every fork, with `_` before it on macOS; `lantern_process_registry_updates` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `config`, `scratch`, `result`.

## Function `lantern_process_slashings`

Penalizes each slashed validator half way to its withdrawable epoch in proportion to the recent slashings.

### Signature

```
lantern_process_slashings(state, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- Returns `LANTERN_OK` with `LANTERN_VALID` in `result` after processing all validators.
- Returns `LANTERN_OK` with `LANTERN_INVALID_OVERFLOW` on arithmetic overflow. A sum or multiplier overflow leaves all balances unchanged. A penalty overflow preserves earlier debits and leaves the current and later balances unchanged.
- Returns `LANTERN_BUFFER_TOO_SMALL` without writing to any buffer when scratch is short.

### Caller must

- Supply a valid `BeaconState` for the selected fork and preset with one balance per validator. Supply separate, eight-byte aligned buffers for the state, configuration, scratch and result.
- Set the scratch size header to its byte capacity. See [Type Scratch](helpers.md#type-scratch) and Limits.

### Function does

- Checks scratch capacity, sums active effective balances and applies a floor of one effective balance increment.
- Sums recent slashings, multiplies by the fork multiplier and caps the product at the total active balance. Checks the sums and product for overflow before applying the cap.
- Debits slashed validators whose withdrawable epoch is the current epoch plus half the slashings window. Each debit stops at zero.
- Before Electra, multiplies the effective balance in increments by the capped amount, divides by total active balance and converts back to Gwei. From Electra onward, first divides the capped amount by total active balance in increments, then multiplies by the validator's effective balance in increments.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V.
- Scratch: S(1).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_slashings` in the object of every fork, with `_` before it on macOS; `lantern_process_slashings` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `config`, `scratch`, `result`.

## Function `lantern_process_eth1_data_reset`

Empties eth1_data_votes when the next epoch starts a voting period.

### Signature

```
lantern_process_eth1_data_reset(state, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`.

### Caller must

- Supply a valid state and the standard config and scratch arguments. The proof accepts any accessible state with at least the phase0 fixed prefix for its preset.
- Align each pointer to 8 bytes and separate the state, scratch and result from each other and from the config.

### Function does

- Reads the slot and clears the vote count when the next epoch is a multiple of the voting period. The backing storage is unchanged.
- Writes `LANTERN_VALID` to the result. Neither config nor scratch is accessed. This step appends no entries and requires no variable workspace.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.
- At most 9 instructions on x86-64, 10 on ARM64 and 12 on RISC-V, including return.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_eth1_data_reset` in the object of every fork, with `_` before it on macOS; `lantern_process_eth1_data_reset` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `config`, `scratch`, `result`.

### Reference

- [ProcessEth1DataReset.spec](../../lean/Reference/LanternReference/ProcessEth1DataReset.lean) uses the current epoch and modulus from pinned ETHLIB. [EpochReset.votesCorrespond](../../lean/Reference/LanternReference/EpochReset.lean) proves agreement with ETHLIB `processEth1DataReset` for states with the loaded slot. The slot, index, and whether a reset occurs are public.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_process_eth1_data_reset/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_process_eth1_data_reset/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_process_eth1_data_reset/Statement.lean) cover the status, result and state writes, frame, ABI, access permissions, stack, effects and termination. Each ISA also checks non-vacuity and both traces.
- [Linked checks](../../tests/runner/check_process_eth1_data_reset_linked.py) compare public fork entries with the proved bytes. [Vectors](../../tests/runner/process_eth1_data_reset.c) check both presets and all eight forks.

### Performance

The section 9 candidate inlines the slot-to-epoch calculation and removes the temporary stack frame. Measurements compare linked Gloas code from `0e054247` with the candidate. Each trial used sequential slots starting at zero with a hot state buffer, alternating the order of the two versions. The candidate was faster in all 15 paired trials per preset. Median nanoseconds per call, mainnet followed by minimal, were as follows.

- AMD EPYC 4345P, Linux x86-64, four million calls per trial — 2.185 to 1.387 and 2.490 to 1.757.
- Apple M5, macOS ARM64, four million calls per trial — 1.648 to 0.941 and 1.819 to 0.928.
- QEMU RISC-V on the EPYC host, 450,000 calls per trial — 41.205 to 14.190 and 41.227 to 14.525. These times measure emulation.


## Function `lantern_process_pending_consolidations`

Transfers eligible balances in queue order and removes the processed entries on success.

### Signature

```
lantern_process_pending_consolidations(state, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK` with `LANTERN_VALID` or `LANTERN_INVALID_OVERFLOW` in `result`.

### Caller must

- Pass disjoint, eight-byte-aligned buffers. The state must contain a valid validator registry, one balance per validator and a queue of consolidations with valid source and target indices.
- Provide a scratch buffer with at least the capacity header. The function needs no additional workspace.

### Function does

- Process the queue in order. Skip a slashed source and stop before the first unslashed source whose withdrawable epoch is later than the next epoch.
- Transfer the smaller of the source balance and its effective balance. A transfer to the same validator leaves balances unchanged.
- If a credit would overflow, set the result to `LANTERN_INVALID_OVERFLOW`. Keep the earlier transfers, leave the failing transfer unapplied and retain the entire queue.
- On success, remove the processed prefix and compact the remaining queue in order. Leave scratch unchanged.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), zero on ARM64 and RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_pending_consolidations` in the object of electra to gloas, with `_` before it on macOS; `lantern_process_pending_consolidations` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `config`, `scratch`, `result`.

## Function `lantern_process_effective_balance_updates`

Sets the effective balance of each validator whose balance left the hysteresis band.

### Signature

```
lantern_process_effective_balance_updates(state, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK` on every call. The result is `LANTERN_VALID` on success or `LANTERN_INVALID_OVERFLOW` on checked addition overflow.

### Caller must

- Supply a valid state for the selected fork and preset. The validator and balance lists have the same length. Their aligned arrays follow the fixed state in that order and fit within its extent.
- Provide a 1,928-byte configuration, a scratch area with a valid size header of at least eight bytes and a writable eight-byte result. All four pointers are eight-byte aligned. Their ranges fit the address space and are pairwise disjoint.

### Function does

- For each validator, compare the balance plus 250,000,000 Gwei with the effective balance. If the sum is smaller, update the effective balance. Otherwise, update only when the effective balance plus 1,250,000,000 Gwei is smaller than the balance.
- Check the first addition for every visited validator and the second only when the first comparison fails. An overflow leaves the state unchanged.
- Round each updated balance down to a multiple of 1,000,000,000 Gwei. Cap it at 32 ETH, except that from Electra onward a validator with withdrawal credential prefix `0x02` has a 2,048 ETH cap.

### Effects

The validator data and branch decisions are public. The leaf reads state, writes the result and may update the effective balance fields. It does not read the result, use configuration or scratch storage, or call another function.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own is eight bytes on x86-64 including the return address and zero on ARM64 and RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_effective_balance_updates` in the object of every fork, with `_` before it on macOS; `lantern_process_effective_balance_updates` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `config`, `scratch`, `result`.

### Reference

The [contract](../../lean/Reference/LanternReference/ProcessEffectiveBalanceUpdates.lean) and [shared proof](../../lean/Proofs/LanternProofs/ProcessEffectiveBalanceUpdates.lean) relate the byte layout and checked update to [ETHLIB processEffectiveBalanceUpdates](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Transition/EpochUpdates.lean).

### Proofs

- The expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_process_effective_balance_updates/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_process_effective_balance_updates/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_process_effective_balance_updates/Statement.lean) cover both presets and all eight forks.
- The [linked checker](../../tests/runner/check_process_effective_balance_updates_linked.py) checks the body and the call from `lantern_process_epoch`, including argument setup, target and continuation.
- The [generator](../../tests/generator/process_effective_balance_updates.py) supplies 2,048 cases to the [ETHLIB runner](../../tests/runner/process_effective_balance_updates_reference.sh) and [binary harness](../../tests/runner/process_effective_balance_updates.c).

### Performance

The first pass checks for overflow before any state write. The second pass reads the rows again and inlines the credential-dependent cap. This removes the call per validator from Electra onward. On the Linux x86-64 mainnet Gloas benchmark, the extra pass costs no measurable time for an empty state and the leaf is faster on all three nonempty workloads below.

Median nanoseconds per call and ranges come from ten alternating pairs after warmup on AMD EPYC 4345P core 12 with `CLOCK_MONOTONIC_RAW`. Each sample contains one million calls for zero or one validator and 3,000 calls for 1,024 validators. The nonempty cases use prefix `0x01` and an effective balance of 32 ETH. A balance of 34 ETH exercises rounding and clamping on every iteration.

| Validators | Balance | Previous | Checked leaf |
|---|---|---|---|
| 0 | — | 0.954 (0.950–0.960) | 0.953 (0.949–0.959) |
| 1 | 32 ETH | 3.091 (3.048–3.117) | 1.382 (1.334–1.403) |
| 1,024 | 32 ETH | 2,184 (2,178–2,191) | 870 (862–883) |
| 1,024 | 34 ETH | 1,986 (1,978–1,993) | 1,809 (1,803–1,816) |

## Function `lantern_process_slashings_reset`

Sets the slashings entry of the next epoch to 0.

### Signature

```
lantern_process_slashings_reset(state, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`.

### Caller must

- Supply a valid state and the standard config and scratch arguments. The proof accepts any accessible state with at least the phase0 fixed prefix for its preset.
- Align each pointer to 8 bytes and separate the state, scratch and result from each other and from the config.

### Function does

- Reads the slot and clears the u64 slashings entry indexed by the next epoch modulo the slashings vector length.
- Writes `LANTERN_VALID` to the result. Neither config nor scratch is accessed. This step appends no entries and requires no variable workspace.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.
- At most 8 instructions on x86-64, 10 on ARM64 and 13 on RISC-V, including return.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_slashings_reset` in the object of every fork, with `_` before it on macOS; `lantern_process_slashings_reset` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `config`, `scratch`, `result`.

### Reference

- [ProcessSlashingsReset.spec](../../lean/Reference/LanternReference/ProcessSlashingsReset.lean) uses the current epoch and modulus from pinned ETHLIB. [EpochReset.slashingsCorrespond](../../lean/Reference/LanternReference/EpochReset.lean) proves agreement with ETHLIB `processSlashingsReset` for states with the loaded slot. The slot, index, and whether a reset occurs are public.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_process_slashings_reset/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_process_slashings_reset/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_process_slashings_reset/Statement.lean) cover the status, result and state writes, frame, ABI, access permissions, stack, effects and termination. Each ISA also checks non-vacuity and both traces.
- [Linked checks](../../tests/runner/check_process_slashings_reset_linked.py) compare public fork entries with the proved bytes. [Vectors](../../tests/runner/process_slashings_reset.c) check both presets and all eight forks.

### Performance

The section 9 candidate inlines the slot-to-epoch calculation and removes the temporary stack frame. Measurements compare linked Gloas code from `0e054247` with the candidate. Each trial used sequential slots starting at zero with a hot state buffer, alternating the order of the two versions. The candidate was faster in all 15 paired trials per preset. Median nanoseconds per call, mainnet followed by minimal, were as follows.

- AMD EPYC 4345P, Linux x86-64, four million calls per trial — 2.176 to 1.382 and 2.178 to 1.385.
- Apple M5, macOS ARM64, four million calls per trial — 1.415 to 0.708 and 1.412 to 0.705.
- QEMU RISC-V on the EPYC host, 450,000 calls per trial — 41.108 to 14.264 and 39.982 to 13.977. These times measure emulation.


## Function `lantern_process_randao_mixes_reset`

Copies the current RANDAO mix into the entry of the next epoch.

### Signature

```
lantern_process_randao_mixes_reset(state, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`.

### Caller must

- Supply a valid state and the standard config and scratch arguments. The proof accepts any accessible state with at least the phase0 fixed prefix for its preset.
- Align each pointer to 8 bytes and separate the state, scratch and result from each other and from the config.

### Function does

- Reads the slot and copies the 32-byte current mix to the next epoch’s position. Both indices wrap at the historical vector length.
- Writes `LANTERN_VALID` to the result. Neither config nor scratch is accessed. This step appends no entries and requires no variable workspace.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.
- At most 18 instructions on x86-64, 19 on ARM64 and 23 on RISC-V, including return.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_randao_mixes_reset` in the object of every fork, with `_` before it on macOS; `lantern_process_randao_mixes_reset` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `config`, `scratch`, `result`.

### Reference

- [ProcessRandaoMixesReset.spec](../../lean/Reference/LanternReference/ProcessRandaoMixesReset.lean) uses the current epoch and modulus from pinned ETHLIB. The `corresponds` theorem in the same file proves agreement with ETHLIB `processRandaoMixesReset` for states with the loaded slot and current mix. The slot and indices are public.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_process_randao_mixes_reset/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_process_randao_mixes_reset/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_process_randao_mixes_reset/Statement.lean) cover the status, result and state writes, frame, ABI, access permissions, stack, effects and termination. Each ISA also checks non-vacuity and both traces.
- [Linked checks](../../tests/runner/check_process_randao_mixes_reset_linked.py) compare public fork entries with the proved bytes. [Vectors](../../tests/runner/process_randao_mixes_reset.c) check both presets and all eight forks.

### Performance

The section 9 candidate inlines the epoch and current mix lookups and removes the temporary stack frame. Measurements compare linked Gloas code from `b710a83a` with the candidate. Each trial used sequential slots starting at zero with a hot state buffer, alternating the order of the two versions. The candidate was faster in all 15 paired trials per preset. Median nanoseconds per call, mainnet followed by minimal, were as follows.

- AMD EPYC 4345P, Linux x86-64, four million calls per trial — 4.371 to 1.710 and 3.317 to 1.772.
- Apple M5, macOS ARM64, four million calls per trial — 1.908 to 0.942 and 1.890 to 0.945.
- QEMU RISC-V on the EPYC host, 450,000 calls per trial — 66.329 to 17.489 and 66.003 to 18.288. These times measure emulation.


## Function `lantern_process_historical_roots_update`

When the next epoch starts a historical batch, appends hash_tree_root of HistoricalBatch(block_roots, state_roots) to historical_roots.

### Signature

```
lantern_process_historical_roots_update(state, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`.
- `LANTERN_BUFFER_TOO_SMALL`: the root is due and historical_roots has no room, or `scratch` is short.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) whose parts have the room named under Limits.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Hashes the state's block_roots and state_roots in place: they are laid out as one HistoricalBatch value.
- Checks the scratch, and the room of each list it may append to, before it changes `state`; when either is short, returns `LANTERN_BUFFER_TOO_SMALL` with `state` unchanged.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_historical_roots_update` in the object of phase0 to bellatrix, with `_` before it on macOS; `lantern_process_historical_roots_update` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `config`, `scratch`, `result`.

## Function `lantern_process_historical_summaries_update`

When the next epoch starts a historical batch, appends the roots of block_roots and state_roots.

### Signature

```
lantern_process_historical_summaries_update(state, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`.
- `LANTERN_BUFFER_TOO_SMALL`: the summary is due and historical_summaries has no room, or `scratch` is short.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) whose parts have the room named under Limits.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Hashes with `ssz_hash_tree_root` of asm-ssz.
- Checks the scratch, and the room of each list it may append to, before it changes `state`; when either is short, returns `LANTERN_BUFFER_TOO_SMALL` with `state` unchanged.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_historical_summaries_update` in the object of capella to gloas, with `_` before it on macOS; `lantern_process_historical_summaries_update` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `config`, `scratch`, `result`.

## Function `lantern_process_participation_flag_updates`

Moves the current participation flags to the previous ones and zeroes the current ones.

### Signature

```
lantern_process_participation_flag_updates(state, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`.

- `LANTERN_BUFFER_TOO_SMALL` if the previous list cannot hold all current flags or the current list cannot hold one byte per validator. All buffers remain unchanged.

### Caller must

- Supply a valid Altair or later state. The previous participation, current participation and inactivity scores offsets are aligned to 8 bytes, ordered, in bounds and beyond the fixed fields. The current flags fit in their existing part.
- Supply disjoint, 8-byte-aligned ranges for state, config, scratch and the 8-byte result. The state is readable and writable. Config and scratch are unused.

### Function does

- Check both list capacities before any write. Copy the current flags into the previous list, set the current flags to zero and update both counts. The two counts need not agree at entry.
- On ARM64 and RISC-V, copy and clear whole words up to the next 8-byte boundary. Unused padding in those final words can change. On x86-64, copy and clear exactly the logical lengths.

### Function never

- Calls another function or the OS, retains a pointer, or allocates scratch space.

### Effects

- Only the result word, the two count words and the described list spans can change. All state inputs are public. The old contents of the result and scratch do not affect execution.

### Limits

- Stack of its own is 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_participation_flag_updates` in the object of altair to gloas, with `_` before it on macOS; `lantern_process_participation_flag_updates` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `config`, `scratch`, `result`.

### Reference

[ParticipationFlagUpdates](../../lean/Reference/LanternReference/ParticipationFlagUpdates.lean) proves the two lists agree with [ETHLIB processParticipationFlagUpdates](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Transition/EpochParticipation.lean#L79) for every represented state from Altair onward and both presets.

### Proofs

- `equal` covers the status, result, counts, flags, memory frame, rollback, return ABI, stack and instruction bound. `publicTrace` and `controlTrace` cover public observations and instruction paths. `nonVacuity` supplies an admissible entry.
- Expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_process_participation_flag_updates/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_process_participation_flag_updates/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_process_participation_flag_updates/Statement.lean).
- The [linked check](../../tests/runner/check_process_participation_flag_updates_linked.py) checks the leaf bytes, the `lantern_process_epoch` argument setup, call destination and both continuation tests on each applicable fork. RISC-V uses a common address displacement into Sail RAM.

### Test vectors

[The generator](../../tests/generator/process_participation_flag_updates.py) covers 1,296 combinations of lengths and capacities, including zero, partial words, exact fits and shortages. [ETHLIB replay](../../tests/runner/process_participation_flag_updates_reference.sh) checks the outputs on both presets. The [mapped harness](../../tests/runner/process_participation_flag_updates.c) checks both lists and counts, result, status, canaries, rollback and ABI at three placements.

### Performance

The leaf inlines the two traversals to remove the stack frame and calls. This duplicates the copy and clear logic. On Linux x86-64 mainnet pinned to logical CPU 12 of an AMD EPYC 4345P, the previous and new linked bodies took 5.26 and 4.00 ns per empty update, 19.77 and 18.57 ns for 256 flags, and 24.70 and 23.64 ns for 1,024 flags. These are medians of ten alternating pairs of one million successful calls after one warm-up pair. The timings cover this processor and workload only.

## Function `lantern_process_participation_record_updates`

Moves current_epoch_attestations to previous_epoch_attestations and empties current_epoch_attestations.

### Signature

```
lantern_process_participation_record_updates(state, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`.
- `LANTERN_BUFFER_TOO_SMALL`: the previous list has less room than the current list's entries take.

### Caller must

- Supply four disjoint, eight-byte-aligned regions that fit in the address space. The Phase 0 state and the result word are writable. The config and scratch pointers follow the epoch interface.
- Provide a valid Phase 0 BeaconState. The previous and current list offsets are aligned and ordered after the fixed fields. Each current record has an aligned inclusive byte length of at least eight, and the complete current list fits in the independently established state extent.

### Function does

- Sum the inclusive record lengths. The difference between the two list offsets gives the previous list's capacity. On shortage, return `LANTERN_BUFFER_TOO_SMALL` with all memory unchanged.
- Otherwise copy each current record, including its padding, to the previous list in order. Set the previous count to the current count, set the current count to zero and write `LANTERN_VALID` to the result.

### Function never

- Reads config, scratch or prior result contents.
- Calls another function, makes an OS call or retains a pointer.

### Effects

- Only the result word, both count words and the copied bytes in the previous list can change. All state inputs are public. The scan reads one length per record. On success the copy reads and writes exactly the occupied span.

### Limits

- Stack of its own is 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V. No scratch bytes are required.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_participation_record_updates` in the object of phase0, with `_` before it on macOS; `lantern_process_participation_record_updates` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `config`, `scratch`, `result`.

### Reference

[ParticipationRecordUpdates](../../lean/Reference/LanternReference/ParticipationRecordUpdates.lean) uses [ETHLIB processParticipationRecordUpdates](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Transition/EpochUpdates.lean#L364). The agreement theorem covers every represented Phase 0 state and every encoding of the current list, including arbitrary record padding.

### Proofs

- `equal` proves the capacity decision, complete byte copy, both new counts, result, rollback, frame, ABI, stack and step bound. `publicTrace` and `controlTrace` compare observations and instruction paths for equal public inputs. `nonVacuity` supplies an admissible entry.
- Expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_process_participation_record_updates/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_process_participation_record_updates/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_process_participation_record_updates/Statement.lean).
- The [linked check](../../tests/runner/check_process_participation_record_updates_linked.py) checks the leaf bytes, the `lantern_process_epoch` argument setup, call destination and both continuation tests. The caller still invokes [record room](#function-lantern_record_room) before mutating state. RISC-V uses a common address displacement into Sail RAM.

### Test vectors

[The generator](../../tests/generator/process_participation_record_updates.py) covers empty and mixed-length lists, zero space, one word short, exact fits and spare capacity. [ETHLIB replay](../../tests/runner/process_participation_record_updates_reference.sh) checks 680 cases for both presets. [The harness](../../tests/runner/process_participation_record_updates.c) checks status, both counts, payload bytes, canaries and ABI with read-only config and scratch.

### Performance

Combining the two size scans and inlining the copy removes the stack frame and two calls. This duplicates the record traversal in the epoch preflight and the leaf. On Linux x86-64 mainnet, pinned to logical CPU 12 of an AMD EPYC 4345P, median times for zero, one and twenty 192-byte records fell from 3.72, 12.72 and 45.34 ns to 2.81, 11.44 and 40.64 ns. Ten alternating pairs of one million calls followed a warm-up pair. Each iteration restored the count. The sample ranges were disjoint for every case. The measurements cover only this workload and processor.

## Function `lantern_initiate_validator_exit`

Sets the exit and withdrawable epochs of a validator that has not exited, through the exit churn.

### Signature

```
lantern_initiate_validator_exit(state, index, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `index` | input | u64, below the number of validators |
| `config` | input | `Config` |
| `scratch` | scratch | `Scratch` |
| `result` | output | `Result` |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, or `LANTERN_INVALID_OVERFLOW` when an epoch leaves the Uint64 range.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short; the state is unchanged.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) whose parts have the room named under Limits.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Before electra: the exit epoch is the latest exit epoch or the activation exit epoch of the current epoch, plus one when that epoch has lantern_get_validator_churn_limit exits.
- Electra and later: the exit epoch of lantern_compute_exit_epoch_and_update_churn.
- Checks the scratch, and the room of each list it may append to, before it changes `state`; when either is short, returns `LANTERN_BUFFER_TOO_SMALL` with `state` unchanged.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 128 bytes on x86-64 (return address included), 128 bytes on ARM64, 128 bytes on RISC-V.
- Scratch: S(1).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_initiate_validator_exit` in the object of every fork, with `_` before it on macOS; `lantern_initiate_validator_exit` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `index`, `config`, `scratch`, `result`.

## Function `lantern_get_validator_churn_limit`

max(MIN_PER_EPOCH_CHURN_LIMIT, the active validators of the current epoch // CHURN_LIMIT_QUOTIENT).

### Signature

```
lantern_get_validator_churn_limit(state, config, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`, always.

### Caller must

- `state` is a valid `BeaconState` value (`include/types.inc`), 8-byte aligned (`state % 8 = 0`), non-wrapping over the fixed `BeaconState` header (`Fits state (beaconStateMinBytes preset)`, `0x2901e8` for `mainnet` and `0x1be8` for `minimal`), and its `validators` table (`[state + validatorsPartOffset, state + validatorsPartOffset + 128 * validatorsCount)`) fits in 64-bit address space (`Fits (state + validatorsPartOffset) (128 * validatorsCount)`).
- `config` is an 8-byte aligned, non-wrapping [`Config`](helpers.md#type-config) buffer (`config % 8 = 0`, `Fits config 1928`) with `config.CHURN_LIMIT_QUOTIENT != 0` (`u64` at `config + 160`).
- `out` is a writable, 8-byte aligned, non-wrapping 8-byte `u64` pointer (`out % 8 = 0`, `Fits out 8`), disjoint from `state`, `state.validators`, and `config` (`Apart`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Computes `current_epoch = state.slot / SLOTS_PER_EPOCH` (`SLOTS_PER_EPOCH` is `32` for `mainnet`, `8` for `minimal`), counts `active_count` of validators `i < state.validators.length` with `activation_epoch <= current_epoch < exit_epoch`, writes `max(config.MIN_PER_EPOCH_CHURN_LIMIT, active_count / config.CHURN_LIMIT_QUOTIENT)` (`EthLib.Consensus.Accessors.getValidatorChurnLimit`) as an 8-byte little-endian `u64` to `out`, leaves all other memory unchanged, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_validator_churn_limit` in the object of phase0 to deneb, with `_` before it on macOS; `lantern_get_validator_churn_limit` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `config`, `out`.

### Reference

- `lean/Reference/LanternReference/GetValidatorChurnLimit.lean`: `Lantern.Reference.GetValidatorChurnLimit.spec` backed by `EthLib.Consensus.Accessors.getValidatorChurnLimit` (`getValidatorChurnLimit_stateAt_eq`), with `Lantern.Reference.GetValidatorChurnLimit.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_get_validator_churn_limit.Equal`): `Lantern.X86_64.lantern_get_validator_churn_limit.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 17 + 10 * validatorsCount m a`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_get_validator_churn_limit.Equal`): `Lantern.ARM64.lantern_get_validator_churn_limit.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 19 + 9 * validatorsCount m a`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_get_validator_churn_limit.Equal`): `Lantern.RISCV64.lantern_get_validator_churn_limit.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 21 + 9 * validatorsCount m a`, `stackBound = 0`).

## Function `lantern_get_validator_activation_churn_limit`

min(MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT, lantern_get_validator_churn_limit(state, config)).

### Signature

```
lantern_get_validator_activation_churn_limit(state, config, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`, always.

### Caller must

- `state` is a valid `BeaconState` value (`include/types.inc`), 8-byte aligned (`state % 8 = 0`), non-wrapping over the fixed `BeaconState` header (`Fits state (beaconStateMinBytes preset)`, `0x2901e8` for `mainnet` and `0x1be8` for `minimal`), and its `validators` table (`[state + validatorsPartOffset, state + validatorsPartOffset + 128 * validatorsCount)`) fits in 64-bit address space (`Fits (state + validatorsPartOffset) (128 * validatorsCount)`).
- `config` is an 8-byte aligned, non-wrapping [`Config`](helpers.md#type-config) buffer (`config % 8 = 0`, `Fits config 1928`) with `config.CHURN_LIMIT_QUOTIENT != 0` (`u64` at `config + 160`).
- `out` is a writable, 8-byte aligned, non-wrapping 8-byte `u64` pointer (`out % 8 = 0`, `Fits out 8`), disjoint from `state`, `state.validators`, and `config` (`Apart`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Calls `lantern_get_validator_churn_limit(state, config, tmp)` into an 8-byte stack temporary, reads `config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT` (`u64` at `config + 168`), writes `min(config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT, lantern_get_validator_churn_limit(state, config))` (`EthLib.Consensus.Accessors.getValidatorActivationChurnLimit`) as an 8-byte little-endian `u64` to `out`, leaves all other non-stack memory unchanged, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 56 bytes on x86-64 (return address included), 48 bytes on ARM64, 48 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_validator_activation_churn_limit` in the object of deneb, with `_` before it on macOS; `lantern_get_validator_activation_churn_limit` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `config`, `out`.

### Reference

- `lean/Reference/LanternReference/GetValidatorActivationChurnLimit.lean`: `Lantern.Reference.GetValidatorActivationChurnLimit.spec` backed by `EthLib.Consensus.Accessors.getValidatorActivationChurnLimit` (`getValidatorActivationChurnLimit_stateAt_eq`), with `Lantern.Reference.GetValidatorActivationChurnLimit.capacity` (`CapacityRulesOutTooSmall`) and `callees := ["lantern_get_validator_churn_limit"]`.

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_get_validator_activation_churn_limit.Equal`): `Lantern.X86_64.lantern_get_validator_activation_churn_limit.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 32 + 10 * validatorsCount m (toChurnArgs a)`, `stackBound = 56`).
- **ARM64** (`LanternProofs.ARM64.lantern_get_validator_activation_churn_limit.Equal`): `Lantern.ARM64.lantern_get_validator_activation_churn_limit.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 14 + Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.stepBound m (toChurnArgs a)`, `stackBound = 48`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_get_validator_activation_churn_limit.Equal`): `Lantern.RISCV64.lantern_get_validator_activation_churn_limit.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 39 + 9 * validatorsCount m (toChurnArgs a)`, `stackBound = 48`).

## Function `lantern_compute_exit_epoch_and_update_churn`

The epoch at which exit_balance may exit, with the exit churn of the state updated for it.

### Signature

```
lantern_compute_exit_epoch_and_update_churn(state, exit_balance, config, scratch, out, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `exit_balance` | input | u64 |
| `config` | input | `Config` |
| `scratch` | scratch | `Scratch` |
| `out` | output | u64 |
| `result` | output | `Result` |

### Returns

- `LANTERN_OK` when the function has written a result.
- `LANTERN_BUFFER_TOO_SMALL` when scratch is short. In that case state, out and result are unchanged.

### Caller must

- Pass six eight-byte-aligned pointers. Supply a valid BeaconState, a u64 exit balance, a Config with a positive churn quotient for this fork, a Scratch buffer with its byte capacity in the first u64 and separate u64 output and result slots.
- Keep state, scratch, out and result separate from one another and from both inputs.

### Function does

- Use the activation exit churn limit in Electra and Fulu and the exit churn limit in Gloas.
- Start at the later of the recorded earliest exit epoch and the activation exit epoch for the current slot. Reset the available balance to the limit when moving to a new starting epoch.
- Advance by the fewest additional epochs needed to cover the exit balance. On success, update the two exit queue fields, write the epoch to out and write `LANTERN_VALID` to result.
- On arithmetic failure, including a zero rate when additional churn is needed, write `LANTERN_INVALID_OVERFLOW` to result and leave state and out unchanged.

### Function never

- Modifies scratch or either input, makes an OS call or keeps a pointer after returning.

### Limits

- Each ISA uses 64 bytes of its own stack, including the x86-64 return address. Conservative bounds including callees are 408 bytes on x86-64, 352 on ARM64 and 416 on RISC-V.
- Scratch needs 32 + 8n bytes for n validators.
- The state, exit balance, configuration and scratch capacity are public.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_compute_exit_epoch_and_update_churn` in the object of electra to gloas, with `_` before it on macOS; `lantern_compute_exit_epoch_and_update_churn` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `exit_balance`, `config`, `scratch`, `out`, `result`.

## Function `lantern_get_balance_churn_limit`

max(MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA, total active balance // CHURN_LIMIT_QUOTIENT), down to a whole increment.

### Signature

```
lantern_get_balance_churn_limit(state, config, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | u64 |

### Returns

- `LANTERN_OK` (`0`) with the rounded limit in `out`.
- `LANTERN_BUFFER_TOO_SMALL` (`1`) if the scratch extent is below `32 + 8 * state.validators.count`.
- `LANTERN_INVALID_OVERFLOW` (`4`) if scratch is sufficient and the sum of active effective balances exceeds the largest `u64`.

### Caller must

- Use the linked fork (Electra, Fulu and Gloas) and preset. Supply `state` and `scratch` as required by [the active balance helper](helpers.md#function-lantern_get_total_active_balance). Their headers must match independently established accessible extents. Scratch of at least eight bytes is accepted, including insufficient capacities.
- Supply an aligned, readable 1,928-byte `Config` with positive `CHURN_LIMIT_QUOTIENT`, and an aligned, writable eight-byte output. All spans start at multiples of eight and fit without wrapping. Separate each writable span from all other arguments, code, constants and stack. Keep every input outside the stack.
- Maintain the core calling convention, memory permissions and exclusive access to writable spans through return. Concurrent callers may share read-only inputs. Exclude concurrent mutation of all inputs.
- Treat public code placement, stack and pointer geometry, scratch capacity, configuration and the active balance helper's public fields as disclosable. The instruction path, accessed addresses, status and output may reveal those values. The caller controls preparation, invocation timing and disclosure of the result.

### Function does

- Calls `lantern_get_total_active_balance` with a private stack result. Propagates either failure without changing any output byte.
- On success, divides the total by `CHURN_LIMIT_QUOTIENT` using unsigned integer division. Takes the larger of this quotient and `MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA`, then rounds down to a multiple of `EFFECTIVE_BALANCE_INCREMENT` (1,000,000,000 Gwei).
- Preserves the state, config and scratch. Neither prior output contents nor scratch bytes beyond the header influence the result.

### Function never

- Makes an OS call, retains a pointer or leaves pending work.

### Limits

- Uses 48 bytes of its own stack on all three ISAs, including the x86-64 return address. Peak bounds including callees are 168 bytes on x86-64, 112 on ARM64 and 176 on RISC-V.
- Scratch capacity `S(1)` rules out a short-buffer return.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_balance_churn_limit` in the object of electra to gloas, with `_` before it on macOS; `lantern_get_balance_churn_limit` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `config`, `scratch`, `out`.

### Reference

- [`Lantern.Reference.GetBalanceChurnLimit`](../../lean/Reference/LanternReference/GetBalanceChurnLimit.lean) uses the [shared churn adapter](../../lean/Reference/LanternReference/BalanceChurn.lean) for ETHLIB `EthLib.Consensus.getBalanceChurnLimit`. The adapter connects the appropriate divisor and minimum to the pinned consensus config.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_get_balance_churn_limit/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_get_balance_churn_limit/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_get_balance_churn_limit/Statement.lean) cover the status, rounded limit, failure rollback, frame, calls, public traces, effects, termination and non-vacuity.
- [x86_64](../../lean/Proofs/LanternProofs/X86_64/lantern_get_balance_churn_limit/Equal.lean) adds at most 24 instructions to the active balance helper’s bound.
- [arm64](../../lean/Proofs/LanternProofs/ARM64/lantern_get_balance_churn_limit/Equal.lean) adds at most 22 instructions to the active balance helper’s bound.
- [riscv64](../../lean/Proofs/LanternProofs/RISCV64/lantern_get_balance_churn_limit/Equal.lean) adds at most 26 instructions to the active balance helper’s bound.
- The proofs follow the call through the active balance helper to the current epoch and epoch-at-slot computations. They include stack restoration, error propagation, visible data accesses and the sequence of instruction addresses.

## Function `lantern_get_activation_exit_churn_limit`

min(MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT, the balance churn limit).

### Signature

```
lantern_get_activation_exit_churn_limit(state, config, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | u64 |

### Returns

- `LANTERN_OK` (`0`) with the capped limit in `out`.
- `LANTERN_BUFFER_TOO_SMALL` (`1`) if the scratch extent is below `32 + 8 * state.validators.count`.
- `LANTERN_INVALID_OVERFLOW` (`4`) if scratch is sufficient and the sum of active effective balances exceeds the largest `u64`.

### Caller must

- Use the linked fork (Electra, Fulu and Gloas) and preset. Supply `state` and `scratch` as required by [the active balance helper](helpers.md#function-lantern_get_total_active_balance). Their headers must match independently established accessible extents. Scratch of at least eight bytes is accepted, including insufficient capacities.
- Supply an aligned, readable 1,928-byte `Config` with positive `CHURN_LIMIT_QUOTIENT`, and an aligned, writable eight-byte output. All spans start at multiples of eight and fit without wrapping. Separate each writable span from all other arguments, code, constants and stack. Keep every input outside the stack.
- Maintain the core calling convention, memory permissions and exclusive access to writable spans through return. Concurrent callers may share read-only inputs. Exclude concurrent mutation of all inputs.
- Treat public code placement, stack and pointer geometry, scratch capacity, configuration and the active balance helper's public fields as disclosable. The instruction path, accessed addresses, status and output may reveal those values. The caller controls preparation, invocation timing and disclosure of the result.

### Function does

- Calls [`lantern_get_balance_churn_limit`](#function-lantern_get_balance_churn_limit) with a temporary output on its own stack. Propagates either failure and leaves all eight output bytes unchanged.
- On success, writes the smaller of the rounded churn limit and `MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT` to `out`. Applies the cap after rounding, including when the cap is zero or between increments.
- Preserves the input state, configuration and scratch. Prior output bytes and scratch contents beyond the header have no effect.

### Function never

- Makes an OS call, retains a pointer or leaves pending work.

### Limits

- Uses 48 bytes of its own stack on all three ISAs, including the x86-64 return address. Peak bounds including callees are 216 bytes on x86-64, 160 on ARM64 and 224 on RISC-V.
- Scratch capacity `S(1)` rules out a short-buffer return.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_activation_exit_churn_limit` in the object of electra to gloas, with `_` before it on macOS; `lantern_get_activation_exit_churn_limit` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `config`, `scratch`, `out`.

### Reference

- [`Lantern.Reference.GetActivationExitChurnLimit`](../../lean/Reference/LanternReference/GetActivationExitChurnLimit.lean) uses the [activation adapter](../../lean/Reference/LanternReference/ActivationChurn.lean) to connect the configuration fields and state to ETHLIB `EthLib.Consensus.getActivationExitChurnLimit`.

### Proofs

- The [x86-64 `equal` statement](../../tests/runner/lean/Registered/X86_64/lantern_get_activation_exit_churn_limit/Statement.lean) and [proof](../../lean/Proofs/LanternProofs/X86_64/lantern_get_activation_exit_churn_limit/Equal.lean) bound this wrapper to at most 17 instructions beyond its callee.
- The [ARM64 `equal` statement](../../tests/runner/lean/Registered/ARM64/lantern_get_activation_exit_churn_limit/Statement.lean) and [proof](../../lean/Proofs/LanternProofs/ARM64/lantern_get_activation_exit_churn_limit/Equal.lean) bound this wrapper to at most 17 instructions beyond its callee.
- The [RISC-V `equal` statement](../../tests/runner/lean/Registered/RISCV64/lantern_get_activation_exit_churn_limit/Statement.lean) and [proof](../../lean/Proofs/LanternProofs/RISCV64/lantern_get_activation_exit_churn_limit/Equal.lean) bound this wrapper to at most 20 instructions beyond its callee.
- The proofs cover status, output, preservation on failure, the linked call chain, frame restoration, effects, termination, public memory and control traces, and a non-vacuous entry state.

## Function `lantern_get_consolidation_churn_limit`

Compute how much stake can be consolidated in one epoch.

### Signature

```
lantern_get_consolidation_churn_limit(state, config, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | u64 |

### Returns

- `LANTERN_OK` (`0`) with the consolidation limit in `out`.
- `LANTERN_BUFFER_TOO_SMALL` (`1`) if the scratch extent is below `32 + 8 * state.validators.count`.
- `LANTERN_INVALID_OVERFLOW` (`4`) if scratch is sufficient and the sum of active effective balances exceeds the largest `u64`.

### Caller must

- Use the linked fork (Electra, Fulu and Gloas) and preset. Supply `state` and `scratch` as required by [the active balance helper](helpers.md#function-lantern_get_total_active_balance). Their headers must match independently established accessible extents. Scratch of at least eight bytes is accepted, including insufficient capacities.
- Supply an aligned, readable 1,928-byte `Config` with positive `CHURN_LIMIT_QUOTIENT` for Electra and Fulu or positive `CONSOLIDATION_CHURN_LIMIT_QUOTIENT` for Gloas, and an aligned, writable eight-byte output. All spans start at multiples of eight and fit without wrapping. Separate each writable span from all other arguments, code, constants and stack. Keep every input outside the stack.
- Maintain the core calling convention, memory permissions and exclusive access to writable spans through return. Concurrent callers may share read-only inputs. Exclude concurrent mutation of all inputs.
- Treat public code placement, stack and pointer geometry, scratch capacity, configuration and the active balance helper's public fields as disclosable. The instruction path, accessed addresses, status and output may reveal those values. The caller controls preparation, invocation timing and disclosure of the result.

### Function does

- On Electra and Fulu, subtracts the [activation and exit limit](#function-lantern_get_activation_exit_churn_limit) from the [balance churn limit](#function-lantern_get_balance_churn_limit). The cap applies after rounding.
- On Gloas, divides total active balance by `CONSOLIDATION_CHURN_LIMIT_QUOTIENT` and rounds down to a multiple of `EFFECTIVE_BALANCE_INCREMENT`.
- Preserves all eight output bytes on failure and checks scratch capacity before testing for overflow.
- Preserves state, configuration and scratch. The old output and scratch contents after the header have no effect on the result.

### Function never

- Makes an OS call, retains a pointer or leaves pending work.

### Limits

- Electra and Fulu allow at most 64 bytes of local stack including the x86-64 return address. Bounds including callees are 280 bytes on x86-64, 224 on ARM64 and 288 on RISC-V.
- Gloas uses 48 bytes of local stack. Bounds including callees are 168 bytes on x86-64, 112 on ARM64 and 176 on RISC-V.
- Scratch capacity `S(1)` rules out a short-buffer return.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_consolidation_churn_limit` in the object of electra to gloas, with `_` before it on macOS; `lantern_get_consolidation_churn_limit` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `config`, `scratch`, `out`.

### Reference

- [The reference](../../lean/Reference/LanternReference/GetConsolidationChurnLimit.lean) uses ETHLIB `EthLib.Consensus.getConsolidationChurnLimit`. For earlier forks, `earlier_eq` relates the two churn helpers to that operation on any state with the same active balance result.

### Proofs

Electra and Fulu [apply the cap locally](../../bench/README.md#one-validator-scan-on-electra-and-fulu) after one balance scan. They use 48 bytes locally. The proved peaks of 216 bytes on x86-64, 160 on ARM64 and 224 on RISC-V fit the published bounds. The proof uses the balance helper on those forks and the total active balance helper on Gloas.

- The [x86-64 `equal` statement](../../tests/runner/lean/Registered/X86_64/lantern_get_consolidation_churn_limit/Statement.lean) and [proof](../../lean/Proofs/LanternProofs/X86_64/lantern_get_consolidation_churn_limit/Equal.lean) bound the wrapper to 18 instructions beyond its callee on Electra and Fulu and 21 on Gloas.
- The [ARM64 `equal` statement](../../tests/runner/lean/Registered/ARM64/lantern_get_consolidation_churn_limit/Statement.lean) and [proof](../../lean/Proofs/LanternProofs/ARM64/lantern_get_consolidation_churn_limit/Equal.lean) bound the wrapper to 18 instructions beyond its callee on Electra and Fulu and 19 on Gloas.
- The [RISC-V `equal` statement](../../tests/runner/lean/Registered/RISCV64/lantern_get_consolidation_churn_limit/Statement.lean) and [proof](../../lean/Proofs/LanternProofs/RISCV64/lantern_get_consolidation_churn_limit/Equal.lean) bound the wrapper to 21 instructions beyond its callee on Electra and Fulu and 26 on Gloas.

## Function `lantern_get_exit_churn_limit`

The larger of MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA and the total active balance // CHURN_LIMIT_QUOTIENT_GLOAS, rounded down to EFFECTIVE_BALANCE_INCREMENT.

### Signature

```
lantern_get_exit_churn_limit(state, config, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | u64 |

### Returns

- `LANTERN_OK` (`0`) with the rounded limit in `out`.
- `LANTERN_BUFFER_TOO_SMALL` (`1`) if the scratch extent is below `32 + 8 * state.validators.count`.
- `LANTERN_INVALID_OVERFLOW` (`4`) if scratch is sufficient and the sum of active effective balances exceeds the largest `u64`.

### Caller must

- Use the linked fork (Gloas) and preset. Supply `state` and `scratch` as required by [the active balance helper](helpers.md#function-lantern_get_total_active_balance). Their headers must match independently established accessible extents. Scratch of at least eight bytes is accepted, including insufficient capacities.
- Supply an aligned, readable 1,928-byte `Config` with positive `CHURN_LIMIT_QUOTIENT_GLOAS`, and an aligned, writable eight-byte output. All spans start at multiples of eight and fit without wrapping. Separate each writable span from all other arguments, code, constants and stack. Keep every input outside the stack.
- Maintain the core calling convention, memory permissions and exclusive access to writable spans through return. Concurrent callers may share read-only inputs. Exclude concurrent mutation of all inputs.
- Treat public code placement, stack and pointer geometry, scratch capacity, configuration and the active balance helper's public fields as disclosable. The instruction path, accessed addresses, status and output may reveal those values. The caller controls preparation, invocation timing and disclosure of the result.

### Function does

- Calls `lantern_get_total_active_balance` with a private stack result. Propagates either failure without changing any output byte.
- On success, divides the total by `CHURN_LIMIT_QUOTIENT_GLOAS` using unsigned integer division. Takes the larger of this quotient and `MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA`, then rounds down to a multiple of `EFFECTIVE_BALANCE_INCREMENT` (1,000,000,000 Gwei).
- Preserves the state, config and scratch. Neither prior output contents nor scratch bytes beyond the header influence the result.

### Function never

- Makes an OS call, retains a pointer or leaves pending work.

### Limits

- Uses 48 bytes of its own stack on all three ISAs, including the x86-64 return address. Peak bounds including callees are 168 bytes on x86-64, 112 on ARM64 and 176 on RISC-V.
- Scratch capacity `S(1)` rules out a short-buffer return.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_exit_churn_limit` in the object of gloas, with `_` before it on macOS; `lantern_get_exit_churn_limit` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `config`, `scratch`, `out`.

### Reference

- [`Lantern.Reference.GetExitChurnLimit`](../../lean/Reference/LanternReference/GetExitChurnLimit.lean) uses the [shared churn adapter](../../lean/Reference/LanternReference/BalanceChurn.lean) for ETHLIB `EthLib.Consensus.getExitChurnLimit`. The adapter connects the appropriate divisor and minimum to the pinned consensus config.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_get_exit_churn_limit/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_get_exit_churn_limit/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_get_exit_churn_limit/Statement.lean) cover the status, rounded limit, failure rollback, frame, calls, public traces, effects, termination and non-vacuity.
- [x86_64](../../lean/Proofs/LanternProofs/X86_64/lantern_get_exit_churn_limit/Equal.lean) adds at most 24 instructions to the active balance helper’s bound.
- [arm64](../../lean/Proofs/LanternProofs/ARM64/lantern_get_exit_churn_limit/Equal.lean) adds at most 22 instructions to the active balance helper’s bound.
- [riscv64](../../lean/Proofs/LanternProofs/RISCV64/lantern_get_exit_churn_limit/Equal.lean) adds at most 26 instructions to the active balance helper’s bound.
- The proofs follow the call through the active balance helper to the current epoch and epoch-at-slot computations. They include stack restoration, error propagation, visible data accesses and the sequence of instruction addresses.

## Function `lantern_get_activation_churn_limit`

lantern_get_exit_churn_limit, at most MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.

### Signature

```
lantern_get_activation_churn_limit(state, config, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | u64 |

### Returns

- `LANTERN_OK` (`0`) with the capped limit in `out`.
- `LANTERN_BUFFER_TOO_SMALL` (`1`) if the scratch extent is below `32 + 8 * state.validators.count`.
- `LANTERN_INVALID_OVERFLOW` (`4`) if scratch is sufficient and the sum of active effective balances exceeds the largest `u64`.

### Caller must

- Use the linked fork (Gloas) and preset. Supply `state` and `scratch` as required by [the active balance helper](helpers.md#function-lantern_get_total_active_balance). Their headers must match independently established accessible extents. Scratch of at least eight bytes is accepted, including insufficient capacities.
- Supply an aligned, readable 1,928-byte `Config` with positive `CHURN_LIMIT_QUOTIENT_GLOAS`, and an aligned, writable eight-byte output. All spans start at multiples of eight and fit without wrapping. Separate each writable span from all other arguments, code, constants and stack. Keep every input outside the stack.
- Maintain the core calling convention, memory permissions and exclusive access to writable spans through return. Concurrent callers may share read-only inputs. Exclude concurrent mutation of all inputs.
- Treat public code placement, stack and pointer geometry, scratch capacity, configuration and the active balance helper's public fields as disclosable. The instruction path, accessed addresses, status and output may reveal those values. The caller controls preparation, invocation timing and disclosure of the result.

### Function does

- Calls [`lantern_get_exit_churn_limit`](#function-lantern_get_exit_churn_limit) with a temporary output on its own stack. Propagates either failure and leaves all eight output bytes unchanged.
- On success, writes the smaller of the rounded churn limit and `MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS` to `out`. Applies the cap after rounding, including when the cap is zero or between increments.
- Preserves the input state, configuration and scratch. Prior output bytes and scratch contents beyond the header have no effect.

### Function never

- Makes an OS call, retains a pointer or leaves pending work.

### Limits

- Uses 48 bytes of its own stack on all three ISAs, including the x86-64 return address. Peak bounds including callees are 216 bytes on x86-64, 160 on ARM64 and 224 on RISC-V.
- Scratch capacity `S(1)` rules out a short-buffer return.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_activation_churn_limit` in the object of gloas, with `_` before it on macOS; `lantern_get_activation_churn_limit` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `config`, `scratch`, `out`.

### Reference

- [`Lantern.Reference.GetActivationChurnLimit`](../../lean/Reference/LanternReference/GetActivationChurnLimit.lean) uses the [activation adapter](../../lean/Reference/LanternReference/ActivationChurn.lean) to connect the configuration fields and state to ETHLIB `EthLib.Consensus.getActivationChurnLimit`.

### Proofs

- The [x86-64 `equal` statement](../../tests/runner/lean/Registered/X86_64/lantern_get_activation_churn_limit/Statement.lean) and [proof](../../lean/Proofs/LanternProofs/X86_64/lantern_get_activation_churn_limit/Equal.lean) bound this wrapper to at most 17 instructions beyond its callee.
- The [ARM64 `equal` statement](../../tests/runner/lean/Registered/ARM64/lantern_get_activation_churn_limit/Statement.lean) and [proof](../../lean/Proofs/LanternProofs/ARM64/lantern_get_activation_churn_limit/Equal.lean) bound this wrapper to at most 17 instructions beyond its callee.
- The [RISC-V `equal` statement](../../tests/runner/lean/Registered/RISCV64/lantern_get_activation_churn_limit/Statement.lean) and [proof](../../lean/Proofs/LanternProofs/RISCV64/lantern_get_activation_churn_limit/Equal.lean) bound this wrapper to at most 20 instructions beyond its callee.
- The proofs cover status, output, preservation on failure, the linked call chain, frame restoration, effects, termination, public memory and control traces, and a non-vacuous entry state.

## Function `lantern_process_pending_deposits`

Applies pending deposits in order while they are finalized, under MAX_PENDING_DEPOSITS_PER_EPOCH and within the churn; postpones deposits of exited validators.

### Signature

```
lantern_process_pending_deposits(state, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, or `LANTERN_INVALID_OVERFLOW`.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short, or the validator lists have room for fewer than MAX_PENDING_DEPOSITS_PER_EPOCH new entries.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) whose parts have the room named under Limits.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- The churn: lantern_get_activation_exit_churn_limit in electra and fulu, lantern_get_activation_churn_limit in gloas.
- Electra: also stops at a deposit request (slot > GENESIS_SLOT) while eth1_deposit_index < deposit_requests_start_index.
- Checks the scratch, and the room of each list it may append to, before it changes `state`; when either is short, returns `LANTERN_BUFFER_TOO_SMALL` with `state` unchanged.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 416 bytes on x86-64 (return address included), 416 bytes on ARM64, 416 bytes on RISC-V.
- Scratch: S(1).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_pending_deposits` in the object of electra to gloas, with `_` before it on macOS; `lantern_process_pending_deposits` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `config`, `scratch`, `result`.

## Function `lantern_apply_pending_deposit`

Increases the balance of the validator with the deposit's public key; when there is none and the signature is valid, adds a validator.

### Signature

```
lantern_apply_pending_deposit(state, deposit, config, scratch) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `deposit` | input | `PendingDeposit` |
| `config` | input | `Config` |
| `scratch` | scratch | `Scratch` |

### Returns

- `LANTERN_OK`: done.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short, or a new validator would not fit; the state is unchanged.

### Caller must

- Keep `deposit` apart from `state`.
- `state` is a valid `BeaconState` value (include/types.inc) whose parts have the room named under Limits.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 192 bytes on x86-64 (return address included), 192 bytes on ARM64, 192 bytes on RISC-V.
- Scratch: S(0).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_apply_pending_deposit` in the object of electra to gloas, with `_` before it on macOS; `lantern_apply_pending_deposit` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `deposit`, `config`, `scratch`.

## Function `lantern_is_valid_deposit_signature`

bls.Verify(pubkey, signing root of the DepositMessage in the deposit domain, signature).

### Signature

```
lantern_is_valid_deposit_signature(deposit, config, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `deposit` | input | The spec's pubkey, withdrawal_credentials, amount and signature, laid out as a `DepositData`; `PendingDeposit` and `DepositRequest` share that layout |
| `config` | input | `Config` |
| `scratch` | scratch | `Scratch` |
| `out` | output | Boolean |

### Returns

- `LANTERN_OK`: `out` holds 1 for a valid signature, else 0.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.

### Caller must

- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Takes the domain of DOMAIN_DEPOSIT with GENESIS_FORK_VERSION and a zero root.
- Verifies with `crypto_bls_verify` of asm-crypto.
- Verifies a signature with `crypto_bls_verify` of asm-crypto.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 224 bytes on x86-64 (return address included), 224 bytes on ARM64, 224 bytes on RISC-V.
- Scratch: S(0).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_is_valid_deposit_signature` in the object of electra to gloas, with `_` before it on macOS; `lantern_is_valid_deposit_signature` inside the object. The object of phase0 to deneb has only the local label.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `deposit`, `config`, `scratch`, `out`.

## Function `lantern_add_validator_to_registry`

Appends the validator of a deposit, its balance, zero participation flags and a zero inactivity score.

### Signature

```
lantern_add_validator_to_registry(state, pubkey, withdrawal_credentials, amount) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `pubkey` | input | BLSPubkey, 48 bytes |
| `withdrawal_credentials` | input | Bytes32 |
| `amount` | input | u64 |

### Returns

- Returns `LANTERN_OK` after appending one entry to each applicable list.
- Returns `LANTERN_BUFFER_TOO_SMALL` without changing any byte of the state if a list lacks room or the registry has reached its limit.

### Caller must

- Supply a valid `BeaconState` for the selected fork and preset with equal counts for the lists updated below.
- Establish that the state header gives the accessible byte extent. The lists may be full.
- Provide exclusive access to the state and keep the three inputs readable and separate from the state throughout the call.
- Align all four pointers to eight bytes.

### Function does

- Checks the registry limit and all applicable list capacities before the first write.
- Appends the deposit validator and the full deposit amount to the validators and balances lists.
- From Altair onward, also appends a zero byte to each participation list and a zero inactivity score.
- Preserves all other bytes, including every existing record.

### Function never

- Makes an OS call.
- Retains any pointer after returning.

### Limits

- Uses eight stack bytes for the return address on x86-64 and no stack space on ARM64 or RISC-V.
- Requires 128 bytes for the new validator and eight bytes for the balance in their respective lists.
- From Altair onward, each participation list needs one byte and the inactivity scores list needs eight bytes.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_add_validator_to_registry` in the object of every fork, with `_` before it on macOS; `lantern_add_validator_to_registry` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `pubkey`, `withdrawal_credentials`, `amount`.

### Reference

- The [Lean contract](../../lean/Reference/LanternReference/AddValidatorToRegistry.lean) specifies the state layout and capacity conditions.
- The [agreement proof](../../lean/Proofs/LanternProofs/AddValidatorToRegistry/Agreement.lean) relates the updates to ETHLIB's `addValidatorToRegistry` for both presets and all eight forks.

### Proofs

- `equal` covers status, list updates, rollback, memory access, return registers and step bounds. The expected statements also check `publicTrace`, `controlTrace` and `nonVacuity` on [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_add_validator_to_registry/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_add_validator_to_registry/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_add_validator_to_registry/Statement.lean).
- The [linked-code check](../../tests/runner/check_add_validator_to_registry_linked.py) binds the body and direct caller sites. The caller supplies the valid state and memory described above. The loader must preserve the checked code and call targets.

## Function `lantern_get_validator_from_deposit`

A validator with FAR_FUTURE_EPOCH epochs and the effective balance of amount, down to an increment and up to its maximum.

### Signature

```
lantern_get_validator_from_deposit(pubkey, withdrawal_credentials, amount, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `pubkey` | input | BLSPubkey, 48 bytes |
| `withdrawal_credentials` | input | Bytes32 |
| `amount` | input | u64 |
| `out` | output | `Validator` |

### Caller must

- Supply readable 48-byte public key, 32-byte withdrawal credentials and eight-byte little-endian amount, and a separate 128-byte writable validator. All four pointers must be eight-byte aligned and the ranges must fit in the address space.
- Keep the inputs stable, the output separate from code and all data separate from the active stack.

### Function does

- Copy the key and credentials. Round the amount down to a multiple of 1,000,000,000 Gwei and cap the effective balance at 32 increments. From Electra onward a credential prefix of 2 raises the cap to 2,048 increments.
- Clear the slashed flag and its padding. Set the four epoch fields to `FAR_FUTURE_EPOCH`.

### Returns

- `LANTERN_OK` with the completed validator in `out`.

### Effects

- The arguments and data are public. Only the validator output may change.

### Function never

- Reads the original output, retains pointers or calls another function.

### Limits

- The stack bound is eight bytes on x86-64 including the return address and zero on ARM64 and RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_validator_from_deposit` in the object of every fork, with `_` before it on macOS; `lantern_get_validator_from_deposit` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `pubkey`, `withdrawal_credentials`, `amount`, `out`.

### Reference

The [reference](../../lean/Reference/LanternReference/GetValidatorFromDeposit.lean) decodes the three inputs and compares the output with [ETHLIB getValidatorFromDeposit](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Transition/Operations.lean). The [shared proof](../../lean/Proofs/LanternProofs/GetValidatorFromDeposit.lean) establishes the rounding and cap calculation and reconstructs the typed validator from the sixteen writes.

### Proofs

- The expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_get_validator_from_deposit/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_get_validator_from_deposit/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_get_validator_from_deposit/Statement.lean) cover both presets and every fork.
- The [linked checker](../../tests/runner/check_get_validator_from_deposit_linked.py) checks the body, argument setup, destination and continuation in `lantern_add_validator_to_registry`.

### Test vectors

[Generated cases](../../tests/generator/get_validator_from_deposit.py) cover all 256 credential prefixes, both caps, increment boundaries and the largest unsigned amount. [ETHLIB replay](../../tests/runner/get_validator_from_deposit_reference.sh) checks the expected results. The [binary harness](../../tests/runner/get_validator_from_deposit.c) checks the status, output, guards and ABI.

### Performance

Computing the cap inline removes the temporary validator and the call to `lantern_get_max_effective_balance`. For mainnet Electra on Linux x86-64, median times fell from 3.423 to 1.622 ns for prefix 1 and 31,000,000,101 Gwei, from 3.426 to 1.624 ns for prefix 1 and 64,000,000,000 Gwei and from 3.426 to 1.627 ns for prefix 2 and the maximum 64-bit amount. Each measurement used ten alternating pairs of one million calls after one warm-up pair, pinned to logical CPU 12 on an AMD EPYC 4345P. The ranges were disjoint in all three cases. These measurements cover only this workload and processor.

## Function `lantern_get_index_for_new_validator`

The number of validators.

### Signature

```
lantern_get_index_for_new_validator(state, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`, always.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) whose parts have the room named under Limits; pass a readable, 8-byte aligned, non-wrapping `BeaconState` pointer for `state` (`Fits state (beaconStateMinBytes preset)` where `beaconStateMinBytes` is `0x2901e8` for `mainnet` and `0x1be8` for `minimal`) and a writable, 8-byte aligned, non-wrapping 8-byte `ValidatorIndex` (`u64`) pointer for `out` (`Fits out 8`), with `out` disjoint from `state` (`Apart out 8 state (beaconStateMinBytes preset)`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Reads `state.validators.length` (`state + 0x80130` for `mainnet`, `state + 0x1130` for `minimal`), writes the 8-byte little-endian `u64` validator count (`EthLib.Consensus.getIndexForNewValidator`) to `out`, leaves all other memory unchanged, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_index_for_new_validator` in the object of altair to gloas, with `_` before it on macOS; `lantern_get_index_for_new_validator` inside the object. The object of phase0 has only the local label.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `out`.

### Reference

- `lean/Reference/LanternReference/GetIndexForNewValidator.lean`: `Lantern.Reference.GetIndexForNewValidator.spec` backed by `ImportedEthLib` (`EthLib.Consensus.getIndexForNewValidator`), with `Lantern.Reference.GetIndexForNewValidator.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_get_index_for_new_validator.Equal`): `Lantern.X86_64.lantern_get_index_for_new_validator.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 4`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_get_index_for_new_validator.Equal`): `Lantern.ARM64.lantern_get_index_for_new_validator.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 6`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_get_index_for_new_validator.Equal`): `Lantern.RISCV64.lantern_get_index_for_new_validator.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 7`, `stackBound = 0`).

## Function `lantern_set_or_append_list`

Writes value at index of a list of the state, or appends it when index is the list's length.

### Signature

```
lantern_set_or_append_list(state, part, index, value) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `part` | input | `PartSpec`: an ABI argument for the spec's list |
| `index` | input | u64, at most the list's length |
| `value` | input | one entry: the stride of `part` in bytes |

### Returns

- `LANTERN_OK`: done.
- `LANTERN_BUFFER_TOO_SMALL`: the append would exceed the fork limit or the storage reserved for the part. The state is unchanged.

### Caller must

- Provide four 8-byte aligned pointers. The three inputs are readable and disjoint from the writable state. The state size in bytes is the first word.
- Supply a valid state and a 24-byte `PartSpec`. Its three little-endian u64 fields are the offset of the list's `PartRef`, the offset of the next part's start field (zero selects the state size) and the entry width in bytes. The two references occupy separate aligned fixed fields. The list starts and ends at aligned offsets within the state.
- The width is one byte or a positive multiple of eight. The count obeys the fork bound, the live entries fit in the part, and the index is at most the count. No spare capacity is required.

### Function does

- Replaces exactly one entry for an index below the count. At the count it checks both the logical bound and the bytes remaining between the destination and the next part. Subtraction avoids overflowing the size of a hypothetical enlarged list.
- On a successful append, increments the count and copies the entry. All other entries and state bytes are preserved. On failure no memory changes.

### Effects

All arguments and list metadata are public. Only the selected entry and, on append, the count can change.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V.
- Before Gloas the list limit is 2^40 entries. The Gloas progressive list has no additional logical bound. Both paths enforce the physical limit.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_set_or_append_list` in the object of altair to gloas, with `_` before it on macOS; `lantern_set_or_append_list` inside the object. The object of phase0 has only the local label.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `part`, `index`, `value`.

### Reference

The [contract](../../lean/Reference/LanternReference/SetOrAppendList.lean) uses the pinned ETHLIB preset and fork limit. The [shared proof](../../lean/Proofs/LanternProofs/SetOrAppendList.lean) relates the byte representation to [ETHLIB setOrAppendList](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Participation.lean) when the destination fits, and proves rollback for insufficient storage.

### Proofs

- The expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_set_or_append_list/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_set_or_append_list/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_set_or_append_list/Statement.lean) cover both presets and all eight forks, including the local Phase 0 body.
- The [linked checker](../../tests/runner/check_set_or_append_list_linked.py) checks each body, call destination, argument setup, continuation and relocated list descriptor.
- The [generator](../../tests/generator/set_or_append_list.py) covers entry widths 1, 8, 40, 96 and 128 with both boundary encodings. The [reference runner](../../tests/runner/set_or_append_list_reference.sh) checks 480 cases against ETHLIB. The [binary harness](../../tests/runner/set_or_append_list.c) checks status and memory across all eight forks.

### Performance

On Linux x86-64, mainnet Gloas, the median time for an 8-byte replacement fell from 3.008 to 2.300 ns. A 128-byte append fell from 10.893 to 10.284 ns. These measurements used logical CPU 12 of an AMD EPYC 4345P and ten alternating pairs of one million calls after one warm-up pair. The ranges for the old and new code were disjoint for each of the five widths on replacement, append and full-list failure.

## Function `lantern_process_sync_committee_updates`

At the end of a sync committee period, the next committee becomes current and a new next committee is chosen.

### Signature

```
lantern_process_sync_committee_updates(state, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, or the failed check of a callee.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) whose parts have the room named under Limits.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Checks the scratch, and the room of each list it may append to, before it changes `state`; when either is short, returns `LANTERN_BUFFER_TOO_SMALL` with `state` unchanged.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.
- Scratch: S(2) + 2 * `SyncCommittee__mem` + 24 + 8 * SYNC_COMMITTEE_SIZE + 24 bytes.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_sync_committee_updates` in the object of altair to gloas, with `_` before it on macOS; `lantern_process_sync_committee_updates` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `config`, `scratch`, `result`.

## Function `lantern_get_next_sync_committee`

The committee of lantern_get_next_sync_committee_indices, with its aggregate public key.

### Signature

```
lantern_get_next_sync_committee(state, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `scratch` | scratch | `Scratch` |
| `out` | output | `SyncCommittee` |

### Returns

- `LANTERN_OK`: `out` holds the committee.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.
- A `LANTERN_INVALID_*` code: a check of a callee failed, or the public keys do not aggregate.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) whose parts have the room named under Limits.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Aggregates with `crypto_bls_eth_aggregate_pubkeys` of asm-crypto.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.
- Scratch: S(2) + `SyncCommittee__mem` + 24 + 8 * SYNC_COMMITTEE_SIZE + 24 bytes.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_next_sync_committee` in the object of altair to gloas, with `_` before it on macOS; `lantern_get_next_sync_committee` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `scratch`, `out`.

## Function `lantern_get_next_sync_committee_indices`

SYNC_COMMITTEE_SIZE validators drawn from the next epoch's active validators, weighted by effective balance.

### Signature

```
lantern_get_next_sync_committee_indices(state, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `scratch` | scratch | `Scratch` |
| `out` | output | `IndexList` with room for SYNC_COMMITTEE_SIZE entries |

### Returns

- `LANTERN_OK`: `out` holds the indices.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short, or `out` has room for fewer than SYNC_COMMITTEE_SIZE entries.
- `LANTERN_INVALID_NO_INDICES`: no validator is active in the next epoch.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) whose parts have the room named under Limits.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Altair to deneb: a candidate passes when effective_balance * 255 >= MAX_EFFECTIVE_BALANCE * sha256(seed + uint_to_bytes(i // 32))[i % 32].
- Electra and later: a candidate passes when effective_balance * 65535 >= MAX_EFFECTIVE_BALANCE_ELECTRA * the two bytes at i % 16 * 2 of sha256(seed + uint_to_bytes(i // 16)).
- Gloas: the spec calls compute_balance_weighted_selection(state, indices, seed, SYNC_COMMITTEE_SIZE, True). Its draw, shuffle and seed are those of the electra steps, so the electra steps give the same members.
- The shuffled index of each candidate is its entry of one lantern_compute_shuffled_permutation of the active validator count, in the second list of scratch.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 240 bytes on x86-64 (return address included), 240 bytes on ARM64, 240 bytes on RISC-V.
- Scratch: S(2).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_next_sync_committee_indices` in the object of altair to gloas, with `_` before it on macOS; `lantern_get_next_sync_committee_indices` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `scratch`, `out`.

## Function `lantern_process_proposer_lookahead`

Shifts the proposer lookahead by one epoch and fills the last epoch with its proposers.

### Signature

```
lantern_process_proposer_lookahead(state, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, or the failed check of a callee.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) whose parts have the room named under Limits.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Checks the scratch, and the room of each list it may append to, before it changes `state`; when either is short, returns `LANTERN_BUFFER_TOO_SMALL` with `state` unchanged.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own with the mainnet preset: 368 bytes on x86-64 (return address included), 368 bytes on ARM64, 368 bytes on RISC-V.
- Stack of its own with the minimal preset: 176 bytes on x86-64 (return address included), 176 bytes on ARM64, 176 bytes on RISC-V.
- Scratch: S(2).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_proposer_lookahead` in the object of fulu to gloas, with `_` before it on macOS; `lantern_process_proposer_lookahead` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `config`, `scratch`, `result`.

## Function `lantern_process_builder_pending_payments`

Moves the payments of the previous epoch whose weight reaches the quorum to the builder pending withdrawals, then shifts the payments by an epoch.

### Signature

```
lantern_process_builder_pending_payments(state, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK` with `LANTERN_VALID` in `result` on success. If the active balance sum overflows, return `LANTERN_OK` with `LANTERN_INVALID_OVERFLOW` in `result` and leave state unchanged.
- `LANTERN_BUFFER_TOO_SMALL` if scratch is short or the withdrawal queue has room for fewer than SLOTS_PER_EPOCH new entries. State and result stay unchanged.

### Caller must

- Pass disjoint, eight-byte-aligned buffers. The Gloas state must have a valid validator registry, two epochs of pending payments, and a withdrawal queue whose current entries fit before the latest execution payload bid.
- Provide a scratch buffer with its actual size header. See [Type Scratch](helpers.md#type-scratch) for S(1).

### Function does

- Check withdrawal capacity and S(1) scratch before any writes. Leave scratch unchanged.
- Sum the effective balances of validators active in the current epoch, checking each addition for overflow. Apply the minimum balance increment, divide by SLOTS_PER_EPOCH, multiply by six and divide by ten, rounding down at each division.
- Append the previous epoch's qualifying withdrawals in order. A payment qualifies if its weight is at least the quorum.
- Move the current epoch's payments into the first half of the window and clear the second half.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), zero on ARM64 and RISC-V.
- Scratch: S(1).
- Room: SLOTS_PER_EPOCH more entries in state.builder_pending_withdrawals.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_builder_pending_payments` in the object of gloas, with `_` before it on macOS; `lantern_process_builder_pending_payments` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `config`, `scratch`, `result`.

## Function `lantern_get_builder_payment_quorum_threshold`

The total active balance // SLOTS_PER_EPOCH * BUILDER_PAYMENT_THRESHOLD_NUMERATOR // BUILDER_PAYMENT_THRESHOLD_DENOMINATOR.

### Signature

```
lantern_get_builder_payment_quorum_threshold(state, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | u64: Gwei |

### Returns

- `LANTERN_OK` (`0`) with the quorum in Gwei in `out`.
- `LANTERN_BUFFER_TOO_SMALL` (`1`) if the scratch extent is less than `32 + 8 * state.validators.count`.
- `LANTERN_INVALID_OVERFLOW` (`4`) if scratch is sufficient and the sum of active effective balances exceeds the largest `u64`.

### Caller must

- Use Gloas and the linked preset. Supply `state` and `scratch` as required by [the active balance helper](helpers.md#function-lantern_get_total_active_balance). Their headers must match independently established accessible extents. The scratch header needs eight bytes even when capacity is insufficient.
- Supply an eight-byte writable output. Align all spans to eight bytes and keep them within the address space. Separate writable spans from other arguments, the stack, code and constants. Keep inputs outside the stack.
- Maintain the core calling convention, permissions and exclusive access to writable spans until return. Concurrent callers may share immutable inputs.
- Treat all argument addresses, code placement, stack geometry, scratch capacity and public active-balance fields as disclosable. The instruction path, memory addresses, status and result may reveal them. The caller controls invocation timing and result disclosure.

### Function does

- Calls `lantern_get_total_active_balance` with a private stack result. Propagates either failure without changing any output byte.
- On success, divides the balance by the preset's slots per epoch, multiplies by six and divides by ten. Both divisions round down. The product fits in a `u64` because both presets have at least eight slots per epoch.
- Preserves the state and scratch. Prior output contents and scratch bytes beyond the header do not affect the result.

### Function never

- Makes an OS call, retains a pointer or leaves pending work.

### Limits

- Uses 112 bytes of its own stack on each ISA, including the x86-64 return address. The peak including callees is 232 bytes on x86-64, 176 on ARM64 and 240 on RISC-V.
- Scratch capacity `S(1)` rules out a short-buffer return.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_builder_payment_quorum_threshold` in the object of gloas, with `_` before it on macOS; `lantern_get_builder_payment_quorum_threshold` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `scratch`, `out`.

### Proofs

- [x86_64](../../lean/Proofs/LanternProofs/X86_64/lantern_get_builder_payment_quorum_threshold/Equal.lean) adds at most 34 instructions to the active balance helper’s bound.
- [arm64](../../lean/Proofs/LanternProofs/ARM64/lantern_get_builder_payment_quorum_threshold/Equal.lean) adds at most 36 instructions to the active balance helper’s bound.
- [riscv64](../../lean/Proofs/LanternProofs/RISCV64/lantern_get_builder_payment_quorum_threshold/Equal.lean) adds at most 40 instructions to the active balance helper’s bound.
- The proofs follow the call through the active balance helper to the current epoch and epoch-at-slot computations. They include stack restoration, error propagation, visible data accesses and the sequence of instruction addresses.

## Function `lantern_process_ptc_window`

Shifts state.ptc_window by one epoch and fills its last epoch with lantern_compute_ptc of each slot.

### Signature

```
lantern_process_ptc_window(state, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, or the failed check of a callee.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- The last epoch is the current epoch + MIN_SEED_LOOKAHEAD + 1; lantern_compute_ptc takes the config's CommitteeCache.
- Checks the scratch before it changes `state`; when it is short, returns `LANTERN_BUFFER_TOO_SMALL` with `state` unchanged.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.
- Scratch: S(4).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_ptc_window` in the object of gloas, with `_` before it on macOS; `lantern_process_ptc_window` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `config`, `scratch`, `result`.

## Function `lantern_process_epoch`

The epoch steps of the spec of its fork, in its order.

### Signature

```
lantern_process_epoch(state, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, or the failed check of a step; on a failed check the later steps do not run.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short, or the state lacks the room of a step: MAX_PENDING_DEPOSITS_PER_EPOCH new validators, one historical summary when one is due, and in gloas SLOTS_PER_EPOCH builder pending withdrawals. Checked before any step runs. From Altair the preflight also reserves room for the current flags in the previous list and one current flag per validator. From Electra both reservations include MAX_PENDING_DEPOSITS_PER_EPOCH extra bytes for possible additions.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) whose parts have the room named under Limits.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Phase0: justification and finalization, rewards and penalties, registry updates, slashings, eth1 data reset, effective balance updates, slashings reset, RANDAO mixes reset, historical roots update, participation record updates.
- Altair and bellatrix: justification and finalization, inactivity updates, rewards and penalties, registry updates, slashings, eth1 data reset, effective balance updates, slashings reset, RANDAO mixes reset, historical roots update, participation flag updates, sync committee updates.
- Capella and deneb: the altair steps, with the historical summaries update for the historical roots update.
- Electra: the capella steps, with pending deposits and pending consolidations after the eth1 data reset.
- Fulu: the electra steps, then the proposer lookahead.
- Gloas: the fulu steps, with builder pending payments after pending consolidations, and the PTC window last.
- Checks the scratch, and the room of each list it may append to, before it changes `state`; when either is short, returns `LANTERN_BUFFER_TOO_SMALL` with `state` unchanged.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 224 bytes on x86-64 (return address included), 224 bytes on ARM64, 224 bytes on RISC-V.
- Scratch: the most of its steps.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_epoch` in the object of every fork, with `_` before it on macOS; `lantern_process_epoch` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `config`, `scratch`, `result`.

## Function `lantern_add_deltas`

Accumulates one Phase 0 reward or penalty component into an initialized list of validator deltas.

### Signature

```
lantern_add_deltas(list, add, n) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `list` | state | initialized list of u64 entries |
| `add` | input | initialized list of u64 entries |
| `n` | input | u64 validator count |

### Returns

- `LANTERN_OK` if all sums fit in u64, including when both lists are empty.
- `LANTERN_INVALID_OVERFLOW` if any sum exceeds the u64 maximum.

### Caller must

- Supply eight-byte-aligned pointers. Independently establish both accessible extents and the eight readable bytes of `n`. Each list has a 24-byte header with its actual size, count `n` and payload offset 24, followed by room for at least `n` u64 entries.
- Keep `n` within the ETHLIB validator registry limit of 2^40. Provide exclusive access to the full extent of `list`, disjoint from both input regions. Keep the inputs stable and all buffers live until return.

### Function does

- Checks each pair of entries for unsigned overflow before writing. On overflow the entire state is unchanged.
- On success replaces each entry of `list` by the corresponding checked sum, preserving its header and unused space.

### Function never

- Calls another function, performs an OS operation or retains any pointer.
- Writes a partial result on failure or returns `BUFFER_TOO_SMALL`.

### Effects

- No external effects.

### Limits

- For `n` entries the instruction bound is `26*n + 22` on x86-64 and `22*n + 20` on ARM64 and RISC-V.
- Stack of its own is 8 bytes on x86-64 including the return address and zero bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_add_deltas`, local to its object.
- Pass pointers in signature order using the section 6 core ABI. Status returns in x0, rax or a0.
- ARM64 changes x0, x9 through x14 and flags. x86-64 changes rax, rcx, r8 through r10 and flags. RISC-V changes a0 and t0 through t5.

### Reference

- [AddDeltas.spec](../../lean/Reference/LanternReference/AddDeltas.lean) uses the pairwise `Uint64.addChecked` operation of the pinned [ETHLIB sumDeltas](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Transition/EpochRewards.lean#L333-L337).

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_add_deltas/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_add_deltas/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_add_deltas/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The isolated proof assumes a caller that establishes the listed entry conditions and a loader that preserves the checked code and execution profile. Counts, entries, addresses and the position of the first overflow are public. The caller is responsible for preparation, invocation timing and use of the result.
- [Linked checks](../../tests/runner/check_add_deltas_linked.py) cover all eight calls from `lantern_phase0_get_attestation_deltas`, their count pointers and status handling. [Vectors](../../tests/runner/add_deltas.c) cover empty lists, exact maximum sums and overflow at every position.

## Function `lantern_record_room`

Whether previous_epoch_attestations can take the current ones.

### Signature

```
lantern_record_room(records, layout) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `records` | input | consecutive Phase 0 pending attestations |
| `layout` | input | two little-endian u64 words giving the count and capacity in bytes |

### Returns

- `LANTERN_OK`: the part of previous_epoch_attestations has room for the entries of current_epoch_attestations.
- `LANTERN_BUFFER_TOO_SMALL`: it has not.

### Caller must

- Resolve the current list from a valid Phase 0 BeaconState. Pass its count and
  the distance from the previous list to the current list in the layout.
- Supply complete records with inclusive little-endian u64 sizes of at least eight
  bytes. Each record and the layout must be 8-byte aligned. Both ranges must fit
  the address space and the occupied byte count must fit in a u64.

### Function does

- Read the size at each record boundary and advance by that many bytes.
- Return `LANTERN_OK` when the sum fits, including an exact fit or an empty list.
  Otherwise return `LANTERN_BUFFER_TOO_SMALL` and leave memory unchanged.

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.
- Keeps a pointer after it returns.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- For `n` records the instruction bounds are `8*n + 11` on ARM64, `7*n + 10` on x86-64 and `7*n + 9` on RISC-V.

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_record_room`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns the status in x0, rax or a0.
- Registers it changes on ARM64 are x0 and x9 to x11, on x86-64 rax, rdi, rcx and r8, and on RISC-V a0 and t0 to t2.
- Argument order: `records`, `layout`.

### Reference

- [`RecordRoom.spec`](../../lean/Reference/LanternReference/RecordRoom.lean) compares the previous list capacity with the sum of the current record sizes decoded with pinned [ETHLIB byte order](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Proofs/ByteOrder.lean). The table layout belongs to Lantern.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_record_room/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_record_room/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_record_room/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace depends on the public table layout and record lengths. The caller establishes the memory and lifetime conditions. The loader preserves the linked instructions and ISA profile.
- The [linked checks](../../tests/runner/check_record_room_linked.py) verify the Phase 0 epoch preflight, its two-pointer argument setup and status check, and the absence of the old second call in the rotation leaf. [Vectors](../../tests/runner/record_room.c) exercise zero to 32 records of varying lengths, exact and insufficient space, and maximum capacity.

## Function `lantern_zero_deltas`

Initializes the zero rewards or penalties for the validators of a state.

### Signature

```
lantern_zero_deltas(n, list) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `n` | input | One little-endian u64 entry count |
| `list` | output | [`IndexList`](helpers.md#type-indexlist) |

### Returns

- `LANTERN_OK` when the count is valid and the complete initialized list fits.
- `LANTERN_INVALID_INDEX` when the count exceeds `VALIDATOR_REGISTRY_LIMIT`. This check precedes the capacity check.
- `LANTERN_BUFFER_TOO_SMALL` when a valid count requires more bytes than `list.size`. This includes an extent of eight to 23 bytes.

### Caller must

- Supply one readable, 8-byte-aligned count word.
- Supply an 8-byte-aligned output with an independently established accessible extent of at least eight bytes. The first word records that exact extent.
- Keep the complete output extent disjoint from the count word, stack, code and constants, and keep both pointers valid until return. The size word describes memory already established by the allocation or enclosing scratch partition.
- Treat the pointers, their extents, the count, the size word and call placement as public. Do not expose prior contents or unused output room through the enclosing caller.

### Function does

- Checks the count before forming `24 + 8 * n`.
- On success writes the offset 24 and count `n`, then calls `lantern_zero` with an aligned private byte-count word and the list's entry address.
- Preserves the size word and all unused room. On either failure preserves the entire output.
- Reads the count and, for a valid count, the size word. Prior contents of the offset, count, entries and unused room cannot affect status, results, addresses or control flow.

### Function never

- Retains a pointer or makes an OS call.

### Limits

- Both presets bound `n` at 2^40 and require `24 + 8 * n` bytes for a successful call.
- Stack including the call to `lantern_zero`: 24 bytes on x86-64, 32 on ARM64 and 16 on RISC-V. The x86-64 count includes both return slots.

### ABI

- Role: L0.
- Symbol: `lantern_zero_deltas`, local to each fork object.
- Convention: core ABI. Argument registers hold pointers and the unsigned 64-bit result register holds status.
- Argument order: `n`, `list`.

### Reference

- The initializer is the zero array in pinned [ETHLIB EpochRewards](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Transition/EpochRewards.lean#L121-L134).
- [`ZeroDeltas.spec`](../../lean/Reference/LanternReference/ZeroDeltas.lean) describes the portable list layout and status checks. Its result lemma relates the zero bytes to the ETHLIB initializer.
- Run `sh tests/runner/zero_deltas_reference.sh` to replay the 588 guarded cases used by each preset against the Lean reference. The shared generator supplies the native harness and the replay checks the initialized list, both failure statuses and rollback, the unchanged count input and size word, and the full input and output page contents. CI replays both 4 KiB and 16 KiB page layouts. The native harness checks page protections and ABI state.

### Proofs

- `equal` establishes the status, initialized list, rollback, preserved memory and ABI state, and stack and step bounds for the exact linked code.
- `publicTrace` establishes equal projected reads, writes, calls, effects and step counts when the public inputs agree.
- `controlTrace` establishes equal sequences of executed instruction addresses under the same public-input condition.
- The claims use the caller requirements above and the linked placement of the verified `lantern_zero` callee. The traces describe architectural execution and the proofs cover the helper's call boundary.
- Registered expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_zero_deltas/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_zero_deltas/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_zero_deltas/Statement.lean).

### Caller paths

- The Altair and later flag and inactivity functions take the count directly from the validated state and pass their independently sized reward and penalty output lists.
- The phase0 reward and penalty step carves two lists of `L(n) = 24 + 8 * n` bytes from `S(13)` plus the pending-attestation room. It passes the remaining `S(11)` plus pending-attestation room to the attestation-delta function.
- That function carves two equally sized component outputs and delegates with `S(9)` plus pending-attestation room. Its source, target and head calls reserve the pending-attestation list and pass the component function scratch with at least `S(7)` bytes. The inclusion-delay and inactivity calls also use the two component outputs.
- Each carved list records its own exact accessible extent. Those extents and the phase0 pending-attestation room are multiples of eight.
- Each direct caller propagates a failed status from either initialization. An enclosing call can leave partial outputs and scratch on failure.

## Type `PartSpec`

Where a list of a `BeaconState` is, for lantern_set_or_append_list.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `ref` | u64 | Offset of the list's PartRef in the state |
| 8 | `next` | u64 | Offset of the next part's PartRef, or 0 when the list's part is the last |
| 16 | `stride` | u64 | Bytes of one entry |

### Rules

- 24 bytes.

## Test vectors

- consensus-spec-tests v1.7.0-beta.5, `tests/<preset>/<fork>/epoch_processing/<handler>/` of each fork, for mainnet and minimal.
  - File: `mainnet.tar.gz` and `minimal.tar.gz` of the release, with the SHA-256 in tests/generator/generate.py.

## Results

<!-- CI generates the tick table for each function here. -->

### `lantern_process_justification_and_finalization`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_get_matching_source_attestations`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_matching_target_attestations`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_matching_head_attestations`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_unslashed_attesting_indices`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_attesting_balance`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_weigh_justification_and_finalization`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_process_inactivity_updates`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_process_rewards_and_penalties`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_get_flag_index_deltas`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_get_inactivity_penalty_deltas`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_get_proposer_reward`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_attestation_component_deltas`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_source_deltas`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_get_target_deltas`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_get_head_deltas`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_get_inclusion_delay_deltas`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_get_attestation_deltas`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_process_registry_updates`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_process_slashings`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_process_eth1_data_reset`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_process_pending_consolidations`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_process_effective_balance_updates`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_process_slashings_reset`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_process_randao_mixes_reset`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_process_historical_roots_update`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_process_historical_summaries_update`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_process_participation_flag_updates`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_process_participation_record_updates`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_initiate_validator_exit`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_validator_churn_limit`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_validator_activation_churn_limit`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_compute_exit_epoch_and_update_churn`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_balance_churn_limit`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_activation_exit_churn_limit`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_consolidation_churn_limit`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_process_pending_deposits`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_apply_pending_deposit`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_is_valid_deposit_signature`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_add_validator_to_registry`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_validator_from_deposit`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_index_for_new_validator`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_set_or_append_list`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_process_sync_committee_updates`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_get_next_sync_committee`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_next_sync_committee_indices`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_process_proposer_lookahead`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_process_epoch`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_add_deltas`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_record_room`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_zero_deltas`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |
