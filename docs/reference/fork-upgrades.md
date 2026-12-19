# Fork upgrades

The upgrade of a state to each fork.

## Contents

### Functions

- [`lantern_upgrade_size`](#function-lantern_upgrade_size): the buffer size of the state that the fork's upgrade writes.
- [`lantern_upgrade_to_altair`](#function-lantern_upgrade_to_altair): a phase0 state as an altair state.
- [`lantern_translate_participation`](#function-lantern_translate_participation): the participation flags of phase0 pending attestations.
- [`lantern_upgrade_to_bellatrix`](#function-lantern_upgrade_to_bellatrix): an altair state as a bellatrix state.
- [`lantern_upgrade_to_capella`](#function-lantern_upgrade_to_capella): a bellatrix state as a capella state.
- [`lantern_upgrade_to_deneb`](#function-lantern_upgrade_to_deneb): a capella state as a deneb state.
- [`lantern_upgrade_to_electra`](#function-lantern_upgrade_to_electra): a deneb state as an electra state.
- [`lantern_upgrade_to_fulu`](#function-lantern_upgrade_to_fulu): an electra state as a fulu state.
- [`lantern_initialize_proposer_lookahead`](#function-lantern_initialize_proposer_lookahead): the proposers of the current and next epochs.
- [`lantern_upgrade_to_gloas`](#function-lantern_upgrade_to_gloas): a fulu state as a gloas state.
- [`lantern_initialize_ptc_window`](#function-lantern_initialize_ptc_window): the PTC window at the fork: the committees of the current and next epochs.
- [`lantern_onboard_builders_from_pending_deposits`](#function-lantern_onboard_builders_from_pending_deposits): applies the pending deposits with a builder credential at the fork.
- [`lantern_sort_by_eligibility`](#function-lantern_sort_by_eligibility): sorts validator indices by activation eligibility epoch, then index.
- [`lantern_upgrade_deposit_count`](#function-lantern_upgrade_deposit_count): the pending deposits that upgrade_to_electra appends.
- [`lantern_upgrade_empty_header`](#function-lantern_upgrade_empty_header): an empty ExecutionPayloadHeader.
- [`lantern_upgrade_header`](#function-lantern_upgrade_header): the ExecutionPayloadHeader of a fork from that of the fork before.
- [`lantern_upgrade_builder_count`](#function-lantern_upgrade_builder_count): the most builders that upgrade_to_gloas adds.
- [`lantern_upgrade_bid`](#function-lantern_upgrade_bid): the ExecutionPayloadBid of upgrade_to_gloas.

## Spec

- Document: [consensus-specs v1.7.0-beta.5](https://github.com/ethereum/consensus-specs/tree/36888ee87b0faa6ad7804b017a0184e8e6e6a1c6/specs), `fork.md` of altair, bellatrix, capella, deneb, electra, fulu and gloas.
- Section: Fork to each fork: upgrade_to_<fork> and the helpers it calls.

## Function `lantern_upgrade_size`

The bytes that lantern_upgrade_to_<fork> of the same object needs for the state it writes from pre with room.

### Signature

```
lantern_upgrade_size(pre, room, size) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `pre` | input | `BeaconState` of the fork before |
| `room` | input | `StateRoom` |
| `size` | output | u64 |

### Returns

- On `LANTERN_OK`, `size` holds the required byte count.
- On `LANTERN_INVALID_OVERFLOW`, the required byte count exceeds 2^64 − 1 and `size` is unchanged.

### Caller must

- `pre` is a valid `BeaconState` value of the fork before.
- Pass 8-byte aligned buffers with nonwrapping extents. The first word of `pre` gives its extent. All part references and their entries must fit. For Electra the balances cover the validator registry.
- Keep `pre` and the 80-byte `room` stable and readable. Give the call exclusive write access to the eight bytes of `size`, disjoint from both inputs, code, stack and the read-only sizing table.
- Treat part layouts, counts, room requests, credentials, activation epochs and balances as public during preparation, invocation and use of the result.

### Function does

- Adds the fixed part of the fork's state and, for each part, the bytes of its entries after the upgrade plus the room for its kind, rounded up to 8, as lantern_beacon_state_copy_size.
- Electra reserves 192 bytes in `pending_deposits` for each validator with activation_epoch FAR_FUTURE_EPOCH and for each other validator with a compounding credential and a balance above MIN_ACTIVATION_BALANCE.
- Gloas reserves 96 bytes in `builders` for each pending deposit of `pre` with a builder credential, the most that lantern_onboard_builders_from_pending_deposits adds.
- Uses predecessor field offsets and checks each product, sum and rounding operation before writing the final size.

### Function never

- Calls another function or makes an OS call.
- Keeps a pointer after it returns.
- Changes `pre` or `room`.

### Limits

- The stack uses eight bytes on x86-64 including the return address, and zero bytes on ARM64 and RISC-V.
- The execution bound is 64 + 48 instructions per part + 24 per scanned record. Electra scans validators and Gloas scans pending deposits. Other forks need no record scan.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_upgrade_size` in the object of altair to gloas, with `_` before it on macOS; `lantern_upgrade_size` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `pre`, `room`, `size`.

### Reference

- The [sizing reference](../../lean/Reference/LanternReference/UpgradeSize.lean) uses Lantern’s portable layout and ETHLIB’s preset bounds, deposit filter and builder filter. The [reference vectors](../../tests/runner/lean/UpgradeSizeVectors.lean) cover both presets and all seven upgrades.
- The [linked checks](../../tests/runner/check_upgrade_size_linked.py) bind the instructions, sizing table, call destinations and status checks in each target build.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_upgrade_size/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_upgrade_size/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_upgrade_size/Statement.lean) cover the result, overflow behavior, ABI, frame, access and control traces, bounds, effects and non-vacuity.

## Function `lantern_upgrade_to_altair`

The altair state of a phase0 state: the shared fields, empty participation and inactivity scores, the participation of pre's previous epoch attestations, and the sync committees.

### Signature

```
lantern_upgrade_to_altair(pre, room, config, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `pre` | input | `BeaconState` of phase0 |
| `room` | input | `StateRoom` |
| `config` | input | `Config` |
| `scratch` | scratch | `Scratch` |
| `out` | output | `BeaconState` of altair |

### Returns

- `LANTERN_OK`: `out` holds the upgraded state.
- `LANTERN_BUFFER_TOO_SMALL`: the `size` of `out` is below what lantern_upgrade_size gives, or `scratch` is short. Checked before `out` is written.
- If the required size overflows, the function returns `LANTERN_INVALID_OVERFLOW` before writing `out`.
- The statuses of lantern_translate_participation and lantern_get_next_sync_committee.

### Caller must

- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.
- `pre` is a valid `BeaconState` value of the fork before.
- The `size` field of `out` is its buffer size.
- `out` is apart from `pre`.

### Function does

- fork = Fork(pre.fork.current_version, ALTAIR_FORK_VERSION, the current epoch).
- Copies the fields that phase0 and altair share.
- Gives previous_epoch_participation, current_epoch_participation and inactivity_scores one zero entry for each validator.
- Calls lantern_translate_participation with pre's previous_epoch_attestations, then sets current_sync_committee and next_sync_committee each to lantern_get_next_sync_committee of `out`.
- Reads `pre` with the layouts of the fork before: include/types.inc of that fork, each type name under the prefix `PRE_` (include/ssz_types.inc, `SSZ_NAMES`).
- Writes into `out` a valid `BeaconState` value of its fork: the fixed part, then the parts in field order, each with the room that `room` ([`StateRoom`](state.md#type-stateroom)) gives, as lantern_beacon_state_copy does; the last part also has the rest of the buffer.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.
- Changes `pre`.

### Limits

- Stack of its own: 336 bytes on x86-64 (return address included), 336 bytes on ARM64, 336 bytes on RISC-V.
- Scratch: S(2) + the scratch of lantern_get_next_sync_committee.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_upgrade_to_altair` in the object of altair, with `_` before it on macOS; `lantern_upgrade_to_altair` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `pre`, `room`, `config`, `scratch`, `out`.

## Function `lantern_translate_participation`

For each pending attestation of pre's previous epoch, adds the flags of lantern_get_attestation_participation_flag_indices to the previous epoch participation of each of its attesters in state.

### Signature

```
lantern_translate_participation(state, pre, scratch) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` of altair |
| `pre` | input | `BeaconState` of phase0, whose previous_epoch_attestations are the pending attestations |
| `scratch` | scratch | `Scratch` |

### Returns

- `LANTERN_OK`: the flags are set.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.
- The statuses of lantern_get_beacon_committee and lantern_get_attestation_participation_flag_indices.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.
- `pre` is a valid `BeaconState` value of the fork before.
- `out` is apart from `pre`.

### Function does

- Takes the attesters from the committee of each attestation's data.slot and data.index and its aggregation_bits.
- Reads `pre` with the layouts of the fork before: include/types.inc of that fork, each type name under the prefix `PRE_` (include/ssz_types.inc, `SSZ_NAMES`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.
- Changes `pre`.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 160 bytes on ARM64, 160 bytes on RISC-V.
- Scratch: S(2).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_translate_participation` in the object of altair, with `_` before it on macOS; `lantern_translate_participation` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `pre`, `scratch`.

## Function `lantern_upgrade_to_bellatrix`

The bellatrix state of an altair state: the shared fields and an empty latest_execution_payload_header.

### Signature

```
lantern_upgrade_to_bellatrix(pre, room, config, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `pre` | input | `BeaconState` of the fork before |
| `room` | input | [`StateRoom`](state.md#type-stateroom) |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | `BeaconState` of bellatrix, its `size` set by the caller |

### Returns

- `LANTERN_OK`: `out` holds the upgraded state.
- `LANTERN_BUFFER_TOO_SMALL`: the `size` of `out` is below what lantern_upgrade_size gives. Checked before `out` is written.
- If the required size overflows, the function returns `LANTERN_INVALID_OVERFLOW` before writing `out`.

### Caller must

- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.
- `pre` is a valid `BeaconState` value of the fork before.
- The `size` field of `out` is its buffer size.
- `out` is apart from `pre`.

### Function does

- fork = Fork(pre.fork.current_version, BELLATRIX_FORK_VERSION, the current epoch).
- Reads `pre` with the layouts of the fork before: include/types.inc of that fork, each type name under the prefix `PRE_` (include/ssz_types.inc, `SSZ_NAMES`).
- Writes into `out` a valid `BeaconState` value of its fork: the fixed part, then the parts in field order, each with the room that `room` ([`StateRoom`](state.md#type-stateroom)) gives, as lantern_beacon_state_copy does; the last part also has the rest of the buffer.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.
- Changes `pre`.

### Limits

- Stack of its own: 336 bytes on x86-64 (return address included), 336 bytes on ARM64, 336 bytes on RISC-V.
- Scratch: S(0).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_upgrade_to_bellatrix` in the object of bellatrix, with `_` before it on macOS; `lantern_upgrade_to_bellatrix` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `pre`, `room`, `config`, `scratch`, `out`.

## Function `lantern_upgrade_to_capella`

The capella state of a bellatrix state: the shared fields, pre's payload header with a zero withdrawals_root, zero withdrawal indices and empty historical_summaries.

### Signature

```
lantern_upgrade_to_capella(pre, room, config, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `pre` | input | `BeaconState` of the fork before |
| `room` | input | [`StateRoom`](state.md#type-stateroom) |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | `BeaconState` of capella, its `size` set by the caller |

### Returns

- As lantern_upgrade_to_bellatrix.

### Caller must

- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.
- `pre` is a valid `BeaconState` value of the fork before.
- The `size` field of `out` is its buffer size.
- `out` is apart from `pre`.

### Function does

- fork = Fork(pre.fork.current_version, CAPELLA_FORK_VERSION, the current epoch).
- Reads `pre` with the layouts of the fork before: include/types.inc of that fork, each type name under the prefix `PRE_` (include/ssz_types.inc, `SSZ_NAMES`).
- Writes into `out` a valid `BeaconState` value of its fork: the fixed part, then the parts in field order, each with the room that `room` ([`StateRoom`](state.md#type-stateroom)) gives, as lantern_beacon_state_copy does; the last part also has the rest of the buffer.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.
- Changes `pre`.

### Limits

- Stack of its own: 336 bytes on x86-64 (return address included), 336 bytes on ARM64, 336 bytes on RISC-V.
- Scratch: S(0).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_upgrade_to_capella` in the object of capella, with `_` before it on macOS; `lantern_upgrade_to_capella` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `pre`, `room`, `config`, `scratch`, `out`.

## Function `lantern_upgrade_to_deneb`

The deneb state of a capella state: the shared fields, and pre's payload header with zero blob_gas_used and excess_blob_gas.

### Signature

```
lantern_upgrade_to_deneb(pre, room, config, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `pre` | input | `BeaconState` of the fork before |
| `room` | input | [`StateRoom`](state.md#type-stateroom) |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | `BeaconState` of deneb, its `size` set by the caller |

### Returns

- As lantern_upgrade_to_bellatrix.

### Caller must

- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.
- `pre` is a valid `BeaconState` value of the fork before.
- The `size` field of `out` is its buffer size.
- `out` is apart from `pre`.

### Function does

- fork = Fork(pre.fork.current_version, DENEB_FORK_VERSION, the current epoch).
- Reads `pre` with the layouts of the fork before: include/types.inc of that fork, each type name under the prefix `PRE_` (include/ssz_types.inc, `SSZ_NAMES`).
- Writes into `out` a valid `BeaconState` value of its fork: the fixed part, then the parts in field order, each with the room that `room` ([`StateRoom`](state.md#type-stateroom)) gives, as lantern_beacon_state_copy does; the last part also has the rest of the buffer.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.
- Changes `pre`.

### Limits

- Stack of its own: 336 bytes on x86-64 (return address included), 336 bytes on ARM64, 336 bytes on RISC-V.
- Scratch: S(0).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_upgrade_to_deneb` in the object of deneb, with `_` before it on macOS; `lantern_upgrade_to_deneb` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `pre`, `room`, `config`, `scratch`, `out`.

## Function `lantern_upgrade_to_electra`

The electra state of a deneb state: the shared fields, the churn fields, and pending deposits for the validators that are not active yet and for the excess balance of compounding validators.

### Signature

```
lantern_upgrade_to_electra(pre, room, config, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `pre` | input | `BeaconState` of the fork before |
| `room` | input | [`StateRoom`](state.md#type-stateroom) |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | `BeaconState` of electra, its `size` set by the caller |

### Returns

- `LANTERN_OK`: `out` holds the upgraded state.
- `LANTERN_BUFFER_TOO_SMALL`: the `size` of `out` is below what lantern_upgrade_size gives, or `scratch` is short. Checked before `out` is written.
- If the required size overflows, the function returns `LANTERN_INVALID_OVERFLOW` before writing `out`.
- The statuses of the churn limit functions and lantern_queue_excess_active_balance.

### Caller must

- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.
- `pre` is a valid `BeaconState` value of the fork before.
- The `size` field of `out` is its buffer size.
- `out` is apart from `pre`.

### Function does

- fork = Fork(pre.fork.current_version, ELECTRA_FORK_VERSION, the current epoch).
- earliest_exit_epoch = max(compute_activation_exit_epoch(epoch), each exit_epoch other than FAR_FUTURE_EPOCH) + 1; earliest_consolidation_epoch = compute_activation_exit_epoch(epoch); deposit_requests_start_index = UNSET_DEPOSIT_REQUESTS_START_INDEX.
- exit_balance_to_consume = lantern_get_activation_exit_churn_limit; consolidation_balance_to_consume = lantern_get_consolidation_churn_limit, of `out`.
- In the order of (activation_eligibility_epoch, index), each validator with activation_epoch FAR_FUTURE_EPOCH gets balance 0, effective_balance 0 and activation_eligibility_epoch FAR_FUTURE_EPOCH, and its balance goes to a PendingDeposit with its pubkey and credentials, the G2 point at infinity as signature and GENESIS_SLOT.
- Then lantern_queue_excess_active_balance for each validator with a compounding credential, in index order.
- Reads `pre` with the layouts of the fork before: include/types.inc of that fork, each type name under the prefix `PRE_` (include/ssz_types.inc, `SSZ_NAMES`).
- Writes into `out` a valid `BeaconState` value of its fork: the fixed part, then the parts in field order, each with the room that `room` ([`StateRoom`](state.md#type-stateroom)) gives, as lantern_beacon_state_copy does; the last part also has the rest of the buffer.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.
- Changes `pre`.

### Limits

- Stack of its own: 336 bytes on x86-64 (return address included), 336 bytes on ARM64, 336 bytes on RISC-V.
- Scratch: S(1).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_upgrade_to_electra` in the object of electra, with `_` before it on macOS; `lantern_upgrade_to_electra` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `pre`, `room`, `config`, `scratch`, `out`.

## Function `lantern_upgrade_to_fulu`

The fulu state of an electra state: the shared fields and proposer_lookahead from lantern_initialize_proposer_lookahead.

### Signature

```
lantern_upgrade_to_fulu(pre, room, config, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `pre` | input | `BeaconState` of the fork before |
| `room` | input | [`StateRoom`](state.md#type-stateroom) |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | `BeaconState` of fulu, its `size` set by the caller |

### Returns

- `LANTERN_OK`: `out` holds the upgraded state.
- `LANTERN_BUFFER_TOO_SMALL`: the `size` of `out` is below what lantern_upgrade_size gives, or `scratch` is short. Checked before `out` is written.
- If the required size overflows, the function returns `LANTERN_INVALID_OVERFLOW` before writing `out`.
- The statuses of lantern_initialize_proposer_lookahead.

### Caller must

- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.
- `pre` is a valid `BeaconState` value of the fork before.
- The `size` field of `out` is its buffer size.
- `out` is apart from `pre`.

### Function does

- fork = Fork(pre.fork.current_version, FULU_FORK_VERSION, the current epoch).
- Reads `pre` with the layouts of the fork before: include/types.inc of that fork, each type name under the prefix `PRE_` (include/ssz_types.inc, `SSZ_NAMES`).
- Writes into `out` a valid `BeaconState` value of its fork: the fixed part, then the parts in field order, each with the room that `room` ([`StateRoom`](state.md#type-stateroom)) gives, as lantern_beacon_state_copy does; the last part also has the rest of the buffer.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.
- Changes `pre`.

### Limits

- Stack of its own: 336 bytes on x86-64 (return address included), 336 bytes on ARM64, 336 bytes on RISC-V.
- Scratch: the scratch of lantern_initialize_proposer_lookahead.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_upgrade_to_fulu` in the object of fulu, with `_` before it on macOS; `lantern_upgrade_to_fulu` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `pre`, `room`, `config`, `scratch`, `out`.

## Function `lantern_initialize_proposer_lookahead`

The proposers of each slot of the current epoch and the MIN_SEED_LOOKAHEAD epochs after it, from lantern_get_beacon_proposer_indices.

### Signature

```
lantern_initialize_proposer_lookahead(state, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` of fulu |
| `scratch` | scratch | `Scratch` |
| `out` | output | `ProposerLookahead`: (MIN_SEED_LOOKAHEAD + 1) * SLOTS_PER_EPOCH validator indices |

### Returns

- `LANTERN_OK`: `out` holds the lookahead.
- The statuses of lantern_get_beacon_proposer_indices.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.
- The `size` field of `out` is its buffer size.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.
- Scratch: the scratch of lantern_get_beacon_proposer_indices.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_initialize_proposer_lookahead` in the object of fulu and gloas, with `_` before it on macOS; `lantern_initialize_proposer_lookahead` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `scratch`, `out`.

## Function `lantern_upgrade_to_gloas`

The gloas state of a fulu state: the shared fields, latest_block_hash, the first bid, execution_payload_availability, ptc_window, and the builders of the pending deposits with a builder credential.

### Signature

```
lantern_upgrade_to_gloas(pre, room, config, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `pre` | input | `BeaconState` of the fork before |
| `room` | input | [`StateRoom`](state.md#type-stateroom) |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | `BeaconState` of gloas, its `size` set by the caller |

### Returns

- `LANTERN_OK`: `out` holds the upgraded state.
- `LANTERN_BUFFER_TOO_SMALL`: the `size` of `out` is below what lantern_upgrade_size gives, or `scratch` is short. Checked before `out` is written.
- If the required size overflows, the function returns `LANTERN_INVALID_OVERFLOW` before writing `out`.
- The statuses of lantern_initialize_ptc_window and lantern_onboard_builders_from_pending_deposits.
- `LANTERN_INVALID_OVERFLOW`: a builder's balance passes 2^64 - 1 in lantern_onboard_builders_from_pending_deposits.

### Caller must

- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.
- `pre` is a valid `BeaconState` value of the fork before.
- The `size` field of `out` is its buffer size.
- `out` is apart from `pre`.

### Function does

- fork = Fork(pre.fork.current_version, GLOAS_FORK_VERSION, the current epoch).
- The lists of `pre` that gloas makes progressive keep their entries; builders, builder_pending_withdrawals, payload_expected_withdrawals, builder_pending_payments and next_withdrawal_builder_index start empty or zero.
- latest_block_hash = pre.latest_execution_payload_header.block_hash; latest_execution_payload_bid from lantern_upgrade_bid.
- execution_payload_availability: every bit 1, then the bit of post.slot % SLOTS_PER_HISTORICAL_ROOT 0.
- ptc_window = lantern_initialize_ptc_window(post), with the committee cache at `CONFIG_COMMITTEE_CACHE` of `config`.
- Then lantern_onboard_builders_from_pending_deposits(post); an invalid code in its result is the status.
- The room of builders has one entry for each pending deposit of `pre` with a builder credential, as lantern_upgrade_size gives.
- Reads `pre` with the layouts of the fork before: include/types.inc of that fork, each type name under the prefix `PRE_` (include/ssz_types.inc, `SSZ_NAMES`).
- Writes into `out` a valid `BeaconState` value of its fork: the fixed part, then the parts in field order, each with the room that `room` ([`StateRoom`](state.md#type-stateroom)) gives, as lantern_beacon_state_copy does; the last part also has the rest of the buffer.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.
- Changes `pre`.

### Limits

- Stack of its own: 336 bytes on x86-64 (return address included), 336 bytes on ARM64, 336 bytes on RISC-V.
- Scratch: S(4).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_upgrade_to_gloas` in the object of gloas, with `_` before it on macOS; `lantern_upgrade_to_gloas` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `pre`, `room`, `config`, `scratch`, `out`.

## Function `lantern_initialize_ptc_window`

The PTC window of the state at the fork: SLOTS_PER_EPOCH empty committees, then the committee of each slot of the current epoch and the MIN_SEED_LOOKAHEAD epochs after it.

### Signature

```
lantern_initialize_ptc_window(state, cache, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` of gloas |
| `cache` | state | [`CommitteeCache`](block-processing.md#type-committeecache), or 0 |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | `PayloadTimelinessCommitteeWindow`: (2 + MIN_SEED_LOOKAHEAD) * SLOTS_PER_EPOCH committees of PTC_SIZE u64 validator indices |

### Returns

- `LANTERN_OK`: `out` holds the window.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short. Checked before `out` is written.
- `LANTERN_INVALID_OVERFLOW`: a slot passes 2^64 - 1.
- The statuses of lantern_compute_ptc.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- The first SLOTS_PER_EPOCH committees are zero: the spec's empty_previous_epoch.
- Then lantern_compute_ptc for each slot from compute_start_slot_at_epoch(get_current_epoch(state)), (1 + MIN_SEED_LOOKAHEAD) * SLOTS_PER_EPOCH slots in order.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 128 bytes on ARM64, 112 bytes on RISC-V.
- Scratch: S(4), the scratch of lantern_compute_ptc.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_initialize_ptc_window` in the object of gloas, with `_` before it on macOS; `lantern_initialize_ptc_window` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `cache`, `scratch`, `out`.

## Function `lantern_onboard_builders_from_pending_deposits`

Applies the pending deposits with a builder credential at the fork: a top up of a builder, a new builder, or a deposit kept for a validator.

### Signature

```
lantern_onboard_builders_from_pending_deposits(state, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` of gloas |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, or `LANTERN_INVALID_OVERFLOW` when a builder's balance passes 2^64 - 1.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short, or state.builders has no room for a new builder of each pending deposit with a builder credential; `state` is unchanged.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) whose parts have the room named under Limits.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- For registry insertion, stage the key, credentials, amount and deposit slot in the 96 bytes of local lookup space that are free after the lookup. This keeps the inputs separate from the writable state.
- Checks the scratch and the room of `state` before any change to `state`.
- Keeps each pending deposit without a builder credential, in order, in place.
- A deposit whose pubkey is a builder's, the builders at that point: the amount goes to that builder's balance.
- Else, with a valid signature (lantern_is_valid_deposit_signature): lantern_add_builder_to_registry(state, pubkey, PAYLOAD_BUILDER_VERSION, withdrawal_credentials[12:], amount, slot).
- Else the deposit is kept when its pubkey is a validator's (lantern_find_pubkey), or when lantern_is_pending_validator is true of the deposits kept so far; else it is dropped.
- Then state.pending_deposits holds the kept deposits.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 208 bytes on x86-64 (return address included), 208 bytes on ARM64, 208 bytes on RISC-V.
- Scratch: S(0).
- Room: one more entry in state.builders for each pending deposit with a builder credential.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_onboard_builders_from_pending_deposits` in the object of gloas, with `_` before it on macOS; `lantern_onboard_builders_from_pending_deposits` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `config`, `scratch`, `result`.

## Function `lantern_sort_by_eligibility`

Order the waiting validators for the Electra upgrade.

### Signature

```
lantern_sort_by_eligibility(entries, count, validators) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `entries` | state | Array of `n` little-endian u64 words |
| `count` | input | One little-endian u64 word containing `n` |
| `validators` | input | Array of `v` validator records, 128 bytes each |

### Returns

Returns `OK` after sorting.

### Caller must

- Supply borrowed eight-byte-aligned buffers with the indicated extents, disjoint from each other. The input and state are public. Each index must be below `v`. The caller supplies the validated list extent independently. The upgrade collects indices from that same list.

### Function does

- Sort the entries by increasing activation eligibility epoch, then by unsigned validator index, using heapsort. Read only the u64 epoch at byte offset 96 of each relevant record. Preserve every occurrence, including duplicates.
- Leave an empty or singleton array unchanged.

### Function never

- Changes the count or validator records, touches an entry beyond the declared range, calls another function or the OS, or retains a pointer.

### Effects

Only the in-place permutation.

### Limits

- Stack use is eight bytes on x86-64 including the return address and zero on ARM64 and RISC-V.
- A conservative instruction bound is `256 * (n+1) * (n+1)`. Sifting descends at most one heap height per root.

### ABI

- Role L0. The local symbol `lantern_sort_by_eligibility` takes three pointers in signature order under the section 6 core ABI.

### Reference

[SortByEligibility](../../lean/Reference/LanternReference/SortByEligibility.lean) uses the ordering in ETHLIB's [preActivationIndices](../../lean/Imports/ethlib/EthLib/Consensus/Transition/Upgrade.lean). Filtering the waiting validators is the caller's responsibility.

### Proofs

- `equal` covers sorting with multiplicities, the state frame, status, ABI, access and control traces, effects and bounds. The expected statements are [X86_64](../../tests/runner/lean/Registered/X86_64/lantern_sort_by_eligibility/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_sort_by_eligibility/Statement.lean), [RISCV64](../../tests/runner/lean/Registered/RISCV64/lantern_sort_by_eligibility/Statement.lean).

## Function `lantern_upgrade_deposit_count`

Count pending deposits for the Electra upgrade of a Deneb state.

### Signature

```
lantern_upgrade_deposit_count(table, query, balances, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | pointer to the first 128-byte Deneb Validator |
| `query` | input | pointer to the two-word validators PartRef |
| `balances` | input | pointer to the first little-endian u64 balance |
| `out` | output | pointer to a little-endian u64 count |

### Returns

- Returns `LANTERN_OK` (0).

### Caller must

- Resolve the validators and balances offsets relative to the same Deneb
  state. The second word of `query` gives the number of rows. Establish
  readable extents of 128 bytes per validator and 8 bytes per balance
  independently of that count. The two lists have equal length.
- Align all arguments to 8 bytes. Keep the writable output word apart from
  every input, code and return address. Keep the inputs stable and the
  output exclusively writable until return. These fields are public.

### Function does

- Counts every validator whose activation epoch is `FAR_FUTURE_EPOCH`.
  The upgrade queues that balance and resets it to zero.
- Among the remaining validators, counts those with compounding withdrawal
  credentials and a balance strictly above `MIN_ACTIVATION_BALANCE`.
- Writes the sum, including zero for empty lists. The upgrade sizing and
  transition functions supply the output in their existing stack frame.

### Function never

- Calls another function or makes an OS call.
- Writes outside the output word.
- Changes the state or retains a pointer after return.

### Effects

- Transfers no ownership.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_upgrade_deposit_count`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes, on ARM64: x0, x2, x9 to x12 and flags.
- Argument order: `table`, `query`, `balances`, `out`.

## Function `lantern_upgrade_empty_header`

Construct the empty Bellatrix execution payload header.

### Signature

```
lantern_upgrade_empty_header(header) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `header` | output | pointer to the fixed 560-byte representation of an empty Bellatrix ExecutionPayloadHeader |

### Returns

- Returns `LANTERN_OK` (0).

### Caller must

- Reserve the 560-byte destination within the new state's header part. Its
  extent is fixed for this constructor. No initial contents are required.
- Supply an 8-byte aligned, exclusively writable destination disjoint
  from code and the return address.

### Function does

- Writes the header size and the offset of the empty extra_data part
  as 560. The count is zero. All remaining fields and padding are zero.

### Function never

- Calls another function or makes an OS call.
- Retains a pointer or writes beyond the 560-byte header.

### Effects

- Transfers no ownership.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_upgrade_empty_header`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes, on ARM64: x0, x9 and x10.
- Argument order: `header`.

## Function `lantern_upgrade_header`

Upgrade the execution payload header from Bellatrix to Capella or from Capella to Deneb.

### Signature

```
lantern_upgrade_header(pre, extra, header) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `pre` | input | previous fixed header, 560 bytes for Bellatrix or 592 for Capella |
| `extra` | input | 32 bytes holding the previous extra_data followed by zero padding |
| `header` | output | new header room of 624 bytes for Capella or 640 for Deneb |

### Caller must

- Supply eight-byte aligned, non-wrapping buffers. Separate the output from both inputs and the inputs and output from stack and code. Synchronize conflicting accesses and keep the inputs stable during the call. All inputs and addresses are public.
- Select the implementation for the destination fork. Pass the previous header's fixed fields and a snapshot of its extra_data. The count at byte 456 is at most 32. The caller resolves the PartRef at byte 448 before the call and copies exactly the count into a zeroed stack slot. The helper does not follow the original offset.
- Supply the whole output room allocated by `UP_CAPACITY`, with arbitrary initial contents.

### Function does

- Follow pinned ETHLIB `ExecutionPayloadHeader.upgrade`. Preserve all shared fields, clear the four alignment bytes after prev_randao, and retain the extra_data count and bytes. Capella adds a zero withdrawals_root. Deneb keeps the withdrawals_root and adds zero blob_gas_used and excess_blob_gas.
- Set the extra_data offset to the destination fixed size (592 or 608). Set the header size to this offset plus the count rounded up to eight bytes. Populate the whole reserved 32-byte tail, including the caller's zero padding.

### Returns

- `LANTERN_OK` after writing the header.

### Function never

- Reads the original output, changes either input, calls a function or makes an OS call.

### Effects

- Writes only the output. Retains no pointer and transfers no ownership.

### Limits

- Stack of its own: 8 bytes on x86-64 including the return address, zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_upgrade_header`, local to its object.
- Convention: the core ABI of section 6. The three pointers arrive in rdi, rsi and rdx on x86-64, x0 through x2 on ARM64 and a0 through a2 on RISC-V.

### Verification

The reference uses `EthLib.Consensus.ExecutionPayloadHeader.upgrade` in the ETHLIB revision pinned in `lean/verification-scope.json`. The vector generator covers both fork layouts, all extra_data counts and varied prior fields and padding. The linked checks cover the caller's conversion from PartRef to padded input as well as the destination and transfer. The leaf proof starts at the three pointer arguments.

## Function `lantern_upgrade_builder_count`

Count Fulu pending deposits with builder credentials to bound the number of builders the Gloas upgrade may add.

### Signature

```
lantern_upgrade_builder_count(table, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | pointer to the first pending deposit |
| `query` | input | pointer to the two-word pending deposits PartRef |
| `out` | output | pointer to a little-endian u64 count |

### Returns

- Returns `LANTERN_OK` (0).

### Caller must

- Use the PartRef and table from the same Fulu state. Apply the relative
  offset in the first word to the state base to obtain the table pointer.
  The second word is the little-endian row count.
- Keep both inputs readable and the separate output writable for the call.
  Keep the output apart from the code and return address. Synchronize access.
  The deposit list and its layout are public.

### Function does

- Tests the first withdrawal credential byte at offset 48 in each 192-byte row.
  Writes the number of builder prefixes (0xb0), counting duplicate deposits
  separately. An empty list yields zero.

### Function never

- Calls another function or makes an OS call.
- Writes outside the output word.
- Changes the state or retains a pointer after return.

### Effects

- Transfers no ownership.

### Limits

- All three pointers are 8-byte aligned. The table, 16-byte descriptor and
  8-byte result fit in the address space. The output overlaps neither input.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_upgrade_builder_count`, local to the Gloas object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns the status in x0, rax or a0.
- Registers it changes on ARM64 are x0 and x9 to x11, on x86-64 rax, rdi and r8, and on RISC-V a0 and t0 to t2.
- Argument order: `table`, `query`, `out`.

### Reference

- [`UpgradeBuilderCount.spec`](../../lean/Reference/LanternReference/UpgradeBuilderCount.lean)
  counts deposits satisfying [ETHLIB's `isBuilderWithdrawalCredential`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Builders.lean).

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_upgrade_builder_count/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_upgrade_builder_count/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_upgrade_builder_count/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace depends on public addresses, row count and credential prefixes.
  The caller establishes memory and lifetime conditions. The loader preserves the linked instructions and ISA profile.
- The [linked checks](../../tests/runner/check_upgrade_builder_count_linked.py) bind both upgrade calls and their argument setup.
  [Vectors](../../tests/runner/upgrade_builder_count.c) exercise all 256 prefix values and mixed lists of up to 16 rows.

## Function `lantern_upgrade_bid`

The ExecutionPayloadBid of upgrade_to_gloas: the self build bid of the last fulu payload.

### Signature

```
lantern_upgrade_bid(pre, scratch, bid) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `pre` | input | Fulu `BeaconState` |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch), borrowed unchanged |
| `bid` | output | `ExecutionPayloadBid` within a BID_ROOM allocation |

### Returns

- `LANTERN_OK` on every admitted call. The first 248 bytes of `bid` hold the complete value, including its size and the empty list descriptor. Bytes beyond this prefix remain unchanged.

### Caller must

- Supply three disjoint, eight-byte-aligned, non-wrapping regions. Reserve BID_ROOM for the nested output. The caller supplies the capacity by construction, so the leaf does not read an output header.
- Provide a valid Fulu state with its byte length at offset zero. Its payload header starts on an eight-byte boundary after the fixed portion and has at least 608 bytes available.
- Provide scratch with a valid size word of at least eight bytes.

### Function does

- parent_block_hash, block_hash, prev_randao and gas_limit from pre.latest_execution_payload_header (parent_hash, block_hash, prev_randao, gas_limit).
- parent_block_root and slot from pre.latest_block_header; builder_index BUILDER_INDEX_SELF_BUILD; the other fields zero, and blob_kzg_commitments empty.
- Set execution_requests_root to the SSZ hash tree root of empty ExecutionRequests. `LanternReference.UpgradeBidRoot` proves the constant against ETHLIB for both presets.
- Reads `pre` with the layouts of the fork before: include/types.inc of that fork, each type name under the prefix `PRE_` (include/ssz_types.inc, `SSZ_NAMES`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.
- Changes `pre` or `scratch`, reads an old bid, or writes outside the 248-byte value.
- Branches on payload data or calls another function. The preset and payload offset are public.

### Limits

- The stack uses eight bytes on x86-64 including the return address, and zero bytes on ARM64 and RISC-V.
- No scratch payload is required. The execution bound is 100 instructions, including return.

### ABI

- Role: L0.
- Symbol: `lantern_upgrade_bid`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `pre`, `scratch`, `bid`.

## Test vectors

- `tests/generator/upgrade_size.py` covers both presets and every fork from Altair through Gloas. The reference checks use ETHLIB for the deposit and builder counts. The linked tests check the output byte count, overflow status, unchanged output on failure and input preservation.

- consensus-spec-tests v1.7.0-beta.5, `tests/<preset>/<fork>/fork/fork/` of altair to gloas, for mainnet and minimal: `pre` in the fork before, `post` in the fork.
- `tests/<preset>/<fork>/transition/core/`: blocks across `fork_epoch`. The runner applies the blocks up to `fork_block` with the fork before, then lantern_process_slots of the fork before to the first slot of `fork_epoch`, then lantern_upgrade_to_<fork>, then the other blocks with the fork.
  - Config: the runner sets the fork's epoch in the config to the case's `fork_epoch`, as the spec's tests do, and restores it after the case.
  - A case with no `post`: some block must be invalid. The case passes when a block gives a status of `LANTERN_OK` with an invalid `result`.
  - File: `mainnet.tar.gz` and `minimal.tar.gz` of the release, with the SHA-256 in tests/generator/generate.py.
  - Cases with `bls_setting` 2 run in `runner-<preset>-<fork>-bls-off`, as in block-processing.md.

## Results

<!-- CI generates the tick table for each function here. -->

### `lantern_upgrade_size`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_upgrade_to_altair`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_translate_participation`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_upgrade_to_bellatrix`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_upgrade_to_capella`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_upgrade_to_deneb`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_upgrade_to_electra`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_upgrade_to_fulu`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_initialize_proposer_lookahead`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_sort_by_eligibility`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_upgrade_deposit_count`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_upgrade_empty_header`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_upgrade_header`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |
