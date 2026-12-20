# Fork choice

Fork choice and data availability.

## Contents

### Functions

- [`lantern_get_forkchoice_store`](#function-lantern_get_forkchoice_store): a store from an anchor state and block.
- [`lantern_store_size`](#function-lantern_store_size): the buffer size of a store with given capacities.
- [`lantern_store_copy`](#function-lantern_store_copy): copies a store into a buffer with more capacity.
- [`lantern_store_justified_checkpoint_state`](#function-lantern_store_justified_checkpoint_state): keeps what the store needs of the justified checkpoint state.
- [`lantern_get_current_slot`](#function-lantern_get_current_slot): the slot of the store's time.
- [`lantern_get_current_store_epoch`](#function-lantern_get_current_store_epoch): the epoch of the store's time.
- [`lantern_get_ancestor`](#function-lantern_get_ancestor): the ancestor of a node at a slot.
- [`lantern_get_checkpoint_block`](#function-lantern_get_checkpoint_block): the block of an epoch in the chain of a root.
- [`lantern_get_weight`](#function-lantern_get_weight): the attesting balance and boost of a node.
- [`lantern_get_filtered_node_tree`](#function-lantern_get_filtered_node_tree): the nodes of the viable branches.
- [`lantern_get_head`](#function-lantern_get_head): the head of LMD GHOST over the viable branches.
- [`lantern_on_tick`](#function-lantern_on_tick): moves the store's time forward.
- [`lantern_on_block`](#function-lantern_on_block): adds a block to the store.
- [`lantern_on_execution_payload_envelope`](#function-lantern_on_execution_payload_envelope): records a verified execution payload envelope.
- [`lantern_verify_execution_payload_envelope`](#function-lantern_verify_execution_payload_envelope): the checks of an envelope against its block's state.
- [`lantern_on_payload_attestation_message`](#function-lantern_on_payload_attestation_message): records the vote of a PTC member.
- [`lantern_validate_merge_block`](#function-lantern_validate_merge_block): checks the terminal PoW block of the first payload.
- [`lantern_is_valid_terminal_pow_block`](#function-lantern_is_valid_terminal_pow_block): whether a PoW block reaches the terminal total difficulty and its parent does not.
- [`lantern_validate_on_attestation`](#function-lantern_validate_on_attestation): the store checks of an attestation.
- [`lantern_store_target_checkpoint_state`](#function-lantern_store_target_checkpoint_state): advances a block state to its checkpoint.
- [`lantern_on_attestation`](#function-lantern_on_attestation): records the votes of an attestation.
- [`lantern_on_attester_slashing`](#function-lantern_on_attester_slashing): records equivocating validators.
- [`lantern_get_proposer_head`](#function-lantern_get_proposer_head): the head to build on, or its parent for a reorg.
- [`lantern_store_payload_status`](#function-lantern_store_payload_status): records a later answer of the execution engine for a block.
- [`lantern_store_prune`](#function-lantern_store_prune): drops the nodes that do not descend from the finalized node.
- [`lantern_is_data_available`](#function-lantern_is_data_available): checks the blobs or the column sidecars of a block.
- [`lantern_verify_data_column_sidecar`](#function-lantern_verify_data_column_sidecar): checks the lengths of a column sidecar.
- [`lantern_verify_data_column_sidecar_kzg_proofs`](#function-lantern_verify_data_column_sidecar_kzg_proofs): checks the cells of a column sidecar.
- [`lantern_ancestor`](#function-lantern_ancestor): get_ancestor of a node, as a node.
- [`lantern_attestation_score`](#function-lantern_attestation_score): get_attestation_score of a node, with the store's balances.
- [`lantern_boost_applies`](#function-lantern_boost_applies): should_apply_proposer_boost after its first two checks: whether the boost applies when the boosted block's parent is from the previous slot.
- [`lantern_boost_committee`](#function-lantern_boost_committee): the members of the committees of one slot, for `STORE_BOOST_COMMITTEE`.
- [`lantern_checkpoint_block`](#function-lantern_checkpoint_block): get_checkpoint_block of a node, as a node.
- [`lantern_committee_fraction`](#function-lantern_committee_fraction): calculate_committee_fraction of the justified state, from the store's total balance.
- [`lantern_filter_tree`](#function-lantern_filter_tree): get_filtered_node_tree as one flag per node.
- [`lantern_find_node`](#function-lantern_find_node): the node of a block root in the store.
- [`lantern_is_proposer_equivocation`](#function-lantern_is_proposer_equivocation): is_proposer_equivocation of the fork choice.
- [`lantern_is_valid_dependent_root`](#function-lantern_is_valid_dependent_root): is_valid_dependent_root of the gloas fork choice.
- [`lantern_head`](#function-lantern_head): get_head of the store, with the weights of lantern_weights.
- [`lantern_notify_ptc_messages`](#function-lantern_notify_ptc_messages): notify_ptc_messages of a block body: the checks of its on_payload_attestation_message calls, or their votes.
- [`lantern_on_tick_per_slot`](#function-lantern_on_tick_per_slot): on_tick_per_slot of the spec.
- [`lantern_payload_vote`](#function-lantern_payload_vote): payload_timeliness or payload_data_availability of a block node: more than half of the PTC voted the value.
- [`lantern_ptc_vote`](#function-lantern_ptc_vote): the positions of a validator in a PTC; when asked, each takes the validator's vote.
- [`lantern_should_build_on_full`](#function-lantern_should_build_on_full): should_build_on_full of the gloas fork choice.
- [`lantern_should_extend_payload`](#function-lantern_should_extend_payload): should_extend_payload of a node, for get_payload_status_tiebreaker.
- [`lantern_u256_lo`](#function-lantern_u256_lo): whether one Uint256 is below another.
- [`lantern_update_checkpoints`](#function-lantern_update_checkpoints): update_checkpoints of the spec.
- [`lantern_update_unrealized_checkpoints`](#function-lantern_update_unrealized_checkpoints): update_unrealized_checkpoints of the spec.
- [`lantern_validate_attestation`](#function-lantern_validate_attestation): validate_on_attestation, with the node of the head vote.
- [`lantern_viable_leaf`](#function-lantern_viable_leaf): the leaf check of filter_node_tree: correct_justified and correct_finalized of a node.
- [`lantern_weight`](#function-lantern_weight): get_weight of a node, with the store's balances.
- [`lantern_weights`](#function-lantern_weights): get_weight of every node at once.

### Types

- [`Store`](#type-store): the fork choice store.
- [`ForkChoiceNode`](#type-forkchoicenode): a node of the spec's fork choice: the index of its `BlockNode` in the store's `blocks`, and in gloas a payload status.
- [`BlockNode`](#type-blocknode): one block of the store.
- [`StoreValidator`](#type-storevalidator): the latest message and justified balance of one validator.
- [`StoreRoom`](#type-storeroom): the capacities of a store.
- [`BlockOptions`](#type-blockoptions): the answers of the execution engine and of data availability for a block.
- [`ColumnSidecars`](#type-columnsidecars): a list of column sidecars.
- [`ForkChoiceNodeList`](#type-forkchoicenodelist): a list of gloas `ForkChoiceNode` values.

## Spec

- Document: [consensus-specs v1.7.0-beta.5](https://github.com/ethereum/consensus-specs/tree/36888ee87b0faa6ad7804b017a0184e8e6e6a1c6/specs), `phase0/fork-choice.md` with the changes of `bellatrix`, `capella`, `deneb`, `fulu` and `gloas`, `bellatrix/optimistic-sync.md`, `gloas/optimistic-sync.md`, and `fulu/p2p-interface.md` for the column sidecar checks.
- Section: Fork choice, each function at its definition in the fork of its object, from phase0 to gloas.

## Function `lantern_get_forkchoice_store`

The store of the anchor: its block as the only node, its epoch and root as all four checkpoints, its state as the justified checkpoint state.

### Signature

```
lantern_get_forkchoice_store(anchor_state, anchor_block, config, room, scratch, store) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `anchor_state` | input | `BeaconState` |
| `anchor_block` | input | `BeaconBlock` |
| `config` | input | `Config` |
| `room` | input | `StoreRoom` |
| `scratch` | scratch | `Scratch` |
| `store` | output | `Store`, its `size` set by the caller |

### Returns

- `LANTERN_OK`: `store` holds the store.
- `LANTERN_BUFFER_TOO_SMALL`: `store` is below lantern_store_size of `room`, `room` has no node or fewer validators than the anchor state, or `scratch` is short.
- `LANTERN_INVALID_ANCHOR`: `anchor_block.state_root` is not hash_tree_root(anchor_state).
- `LANTERN_INVALID_OVERFLOW`: the anchor slot's time does not fit in a Uint64.

### Caller must

- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.
- `config` is the store's copy, made by lantern_get_forkchoice_store.

### Function does

- Sets `genesis_time_ms` to seconds_to_milliseconds(genesis_time), which gives UINT64_MAX when the product does not fit.
- Gives the anchor node `parent` `NODE_NONE`, `timely` 0 (gloas: both bits, as block_timeliness is [True, True]), `justified_checkpoint` the anchor state's `current_justified_checkpoint`, and `unrealized_justified_checkpoint` the anchor checkpoint.
- Gives the anchor node `payload_status` `VALID` and, from bellatrix, `block_hash` the anchor state's `latest_execution_payload_header.block_hash`: the payload hash of the chain at the anchor, the `parent_hash` of the next payload (prepare_execution_payload). The genesis block's body has the empty payload, while a genesis state after the merge has the execution genesis block's header; for another anchor block, process_execution_payload made the header from its payload, so the two hashes are the same. From bellatrix to fulu, `parent_block_hash` is the `parent_hash` of the anchor block's payload; before bellatrix both hashes are zero.
- Gloas: `block_hash` and `parent_block_hash` are the `block_hash` and `parent_block_hash` of the anchor block's bid, and `payload_verified` is 0, as `payloads` starts empty. Before gloas `payload_verified` is 1.
- Every anchor node has `parent_payload` `FULL`, `payload_parent` `NODE_NONE`, and no PTC votes (payload_timeliness_vote and payload_data_availability_vote of [None] * PTC_SIZE).
- Gives `room.nodes` and `room.validators` entries of capacity to the two parts; every `StoreValidator` starts with no latest message.
- Ends with lantern_store_justified_checkpoint_state of the anchor state.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 192 bytes on x86-64 (return address included), 192 bytes on ARM64, 176 bytes on RISC-V.
- Scratch: S(0).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_forkchoice_store` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_get_forkchoice_store` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `anchor_state`, `anchor_block`, `config`, `room`, `scratch`, `store`.

## Function `lantern_store_size`

Compute the byte size of a fork-choice Store for the requested capacities.

### Signature

```
lantern_store_size(room, size) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `room` | input | [StoreRoom](#type-storeroom) |
| `size` | output | u64 |

### Caller must

- Provide a readable 16-byte room and a separate readable and writable eight-byte size word. Align both spans to eight bytes and keep them within the address space.
- Keep both spans valid during the call, provide exclusive access to the output and prevent concurrent writes to the input. Provide mapped code and a valid core ABI return environment.
- Treat both capacity words, the preset, addresses, invocation and outcome as public. Every u64 capacity and every initial output is accepted.

### Returns

- `LANTERN_OK` when the exact size fits in a u64. The output holds that size in little-endian order.
- `LANTERN_INVALID_OVERFLOW` when the exact size exceeds the u64 range. The output retains its original eight bytes.

### Function does

- Computes `STORE_FIXED + room.nodes * BlockNode__mem + room.validators * StoreValidator__mem`. The fixed header occupies 2,224 bytes. Each validator occupies 32 bytes. Each block uses 320 bytes plus half of the preset's PTC_SIZE in bytes, totaling 576 bytes on mainnet and 328 on minimal.
- Checks the validator product, node product, combined length and final addition before writing. Overflow in the first product may return before reading the node count.

### Function never

- Writes outside the size word, changes the room or uses the previous output to compute its result.
- Calls another function or the OS, retains any pointers, acquires resources or sends notifications.

### Limits

- Uses eight stack bytes on x86-64 including the incoming return address and zero on ARM64 and RISC-V.
- Executes at most 16 modeled instructions on x86-64 and ARM64 and 18 on RISC-V including return.

### ABI

- Role: L0.
- Symbol: `lantern_store_size` and `lx_lantern_store_size` for the LX build, with a leading underscore on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `room`, `size`.

### Reference

- The [StoreSize adapter](../../lean/Reference/LanternReference/StoreSize.lean) implements this document's byte layout with pinned [EthLib presets](../../lean/Imports/ethlib/EthLib/Consensus/Preset.lean) and [checked u64 arithmetic](../../lean/Imports/ethlib/EthLib/Base/Uint64.lean).
- The [generator](../../tests/generator/store_size.py) tests product and sum boundaries. The [Lean replay](../../tests/runner/lean/StoreSizeVectors.lean) and [guarded runner](../../tests/runner/store_size.c) consume the same rows.

### Proofs

- The expected `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_store_size/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_store_size/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_store_size/Statement.lean) cover the two preset images, status, memory, modeled ABI, instruction bounds and public traces.
- The [linked checker](../../tests/runner/check_store_size_linked.py) validates the resolved calls from Store copy, fork initialization, application startup and growth, including the startup status test. The callers retain their own entry and rollback obligations.
- The environment supplies the mappings. RISC-V assumes scalar Sail RAM and checks placement with a 2³¹ address translation. The x86-64 and ARM64 models omit the x87 control word and FPCR respectively.

## Function does


### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_store_size`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `room`, `size`.

## Function `lantern_store_copy`

Copies store into out with the capacities of room: the resize function of the `Store` (ARCHITECTURE.md section 6).

### Signature

```
lantern_store_copy(store, room, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | [`Store`](#type-store) |
| `room` | input | [`StoreRoom`](#type-storeroom) |
| `out` | output | [`Store`](#type-store), its `size` set by the caller |

### Returns

- `LANTERN_OK` indicates that the store fits and the copy is complete.
- `LANTERN_BUFFER_TOO_SMALL` leaves the output unchanged when either requested capacity is below its live count, the requested size overflows a u64 or the output cannot hold that many bytes.

### Function does

- Preserves the size word in the destination and copies the fixed header with updated offsets and validator count. Blocks begin at byte 2,224. Validators follow the full reserved block area.
- Copies the live blocks and validators without changing their contents. Each new validator has four words, in order, equal to zero, the maximum u64, zero and zero. This denotes no latest message, balance or flags.

### Caller must

- Supply an aligned, valid source store for the selected preset. The live blocks precede the validator entries. Both offsets must be multiples of eight and both parts must fit.
- Align the room and output pointers to eight bytes. Keep the output disjoint from both inputs and write its byte size in the first word.

### Function never

- Changes either input, writes to unused block slots, performs an OS call or retains pointers.

### Limits

- The x86-64 return address uses eight bytes of stack. ARM64 and RISC-V use no stack.

### ABI

- Role: L0.
- Symbol: `lantern_store_copy`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `store`, `room`, `out`.

### Verification

The reference checks the requested layout with the same ETHLIB arithmetic as `lantern_store_size`. Each ISA proof relates all copied bytes and initialized entries to the source and requested capacities. The linked-code checks cover the call from `lantern_app_grow` in each application profile.

## Function `lantern_store_justified_checkpoint_state`

Keeps the balances of state as those of `store.checkpoint_states[store.justified_checkpoint]`.

### Signature

```
lantern_store_justified_checkpoint_state(store, state) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | state | `Store` |
| `state` | input | `BeaconState`: the checkpoint state of `store.justified_checkpoint` |

### Returns

- `LANTERN_OK`: done.
- `LANTERN_BUFFER_TOO_SMALL`: the store has fewer `StoreValidator` entries than the state has validators. The store is unchanged.
- `LANTERN_INVALID_OVERFLOW`: the sum of the balances does not fit. The store is unchanged.

### Caller must

- Pass the state of store_target_checkpoint_state for `store.justified_checkpoint`, or the anchor state for the anchor checkpoint.
- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Supply separate, 8-byte-aligned store and state mappings with independently known extents matching the encoded sizes. The store entries and validator registry follow their fixed headers and fit inside those mappings.

### Function does

- For each entry i: `effective_balance` of validator i, `STORE_IN_REGISTRY`, and `STORE_ACTIVE_UNSLASHED` when it is active at get_current_epoch(state) and not slashed; entries past the registry get 0 and lose both flags. `STORE_EQUIVOCATING`, `STORE_PAYLOAD_PRESENT` and `STORE_BOOST_COMMITTEE` stay.
- Sets `balances_total` to get_total_balance of the active unslashed validators, and `balances_checkpoint` to `justified_checkpoint`.
- Makes every check before it changes `store`, so a call that fails a spec check leaves `store` unchanged ("Invalid calls to handlers must not modify store").

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_store_justified_checkpoint_state` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_store_justified_checkpoint_state` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `store`, `state`.

### Reference

The [reference](../../lean/Reference/LanternReference/StoreJustifiedCheckpointState.lean) uses ETHLIB's [epoch calculation](../../lean/Imports/ethlib/EthLib/Consensus/Time.lean) and [active validator predicate and marked sum](../../lean/Imports/ethlib/EthLib/Consensus/Accessors.lean). It sums in unbounded arithmetic to detect overflow before applying the preset's minimum balance. The [generator](../../tests/generator/store_justified_checkpoint_state.py), [Lean replay](../../tests/runner/lean/StoreJustifiedCheckpointStateVectors.lean) and [guarded runner](../../tests/runner/store_justified_checkpoint_state.c) cover both presets.

### Proofs

The [shared proof](../../lean/Proofs/LanternProofs/StoreJustifiedCheckpointState.lean) tracks the validation pass, the per-entry writes, and the five checkpoint words. The expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_store_justified_checkpoint_state/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_store_justified_checkpoint_state/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_store_justified_checkpoint_state/Statement.lean) cover status, rollback, memory, the modeled ABI, termination, and traces for public inputs.

The [linked checker](../../tests/runner/check_store_justified_checkpoint_state_linked.py) binds each fork's body and checks the resolved calls from `lantern_get_forkchoice_store` and `lantern_node_run`. Callers remain responsible for supplying the correct checkpoint and valid extents. The environment supplies the mappings. The x86-64 and ARM64 models omit the x87 control word and FPCR respectively. The RISC-V proof assumes scalar Sail RAM.

## Function `lantern_get_current_slot`

(store.time_ms - store.genesis_time_ms) // SLOT_DURATION_MS.

### Signature

```
lantern_get_current_slot(store, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | [`Store`](#type-store) |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`: `out` holds the slot.
- `LANTERN_INVALID_OVERFLOW`: `time_ms` is before `genesis_time_ms`.

### Caller must

- Pass a valid, readable, 8-byte aligned, non-wrapping `Store` buffer `store` of at least `STORE_FIXED` (`2224`) bytes (`store % 8 == 0`, `Fits store 2224`).
- Pass a valid, writable, 8-byte aligned, non-wrapping 8-byte `u64` buffer `out` (`out % 8 == 0`, `Fits out 8`).
- Keep `store` (`2224` bytes) and `out` (`8` bytes) byte-disjoint (`Apart store 2224 out 8`).
- Ensure `store.config.SLOT_DURATION_MS` (64-bit unsigned integer at `store + 416`) is nonzero.

### Function does

- Reads `store.time_ms` (at `store + 8`) and `store.genesis_time_ms` (at `store + 16`).
- If `store.time_ms < store.genesis_time_ms`, returns `LANTERN_INVALID_OVERFLOW` (`4`) without modifying `out` or any other memory.
- Otherwise, reads `store.config.SLOT_DURATION_MS` (at `store + 416`), writes `(store.time_ms - store.genesis_time_ms) // store.config.SLOT_DURATION_MS` as a little-endian 64-bit unsigned integer to `out`, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_current_slot` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_get_current_slot` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `store`, `out`.

### Reference

- `lean/Reference/LanternReference/GetCurrentSlot.lean`: `Lantern.Reference.GetCurrentSlot.spec` backed by `ImportedEthLib` (`EthLib.Consensus.Store.getCurrentSlot`), with `Lantern.Reference.GetCurrentSlot.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_get_current_slot.Equal`): `Lantern.X86_64.lantern_get_current_slot.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 8`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_get_current_slot.Equal`): `Lantern.ARM64.lantern_get_current_slot.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 9`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_get_current_slot.Equal`): `Lantern.RISCV64.lantern_get_current_slot.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 9`, `stackBound = 0`).

## Function `lantern_get_current_store_epoch`

compute_epoch_at_slot(get_current_slot(store)).

### Signature

```
lantern_get_current_store_epoch(store, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | [`Store`](#type-store) |
| `out` | output | u64 |

### Returns

- As lantern_get_current_slot.

### Caller must

- `store` points to an 8-byte aligned, non-wrapping `Store` buffer (fixed header `STORE_FIXED = 2224` bytes) with nonzero `store.config.SLOT_DURATION_MS`.
- `out` points to an 8-byte aligned, non-wrapping 8-byte `u64` output buffer, byte-disjoint from `store`.

### Function does


### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_current_store_epoch` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_get_current_store_epoch` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `store`, `out`.

### Reference

- `lean/Reference/LanternReference/GetCurrentStoreEpoch.lean`: `Lantern.Reference.GetCurrentStoreEpoch.spec` backed by `ImportedEthLib` (`EthLib.Consensus.Store.getCurrentStoreEpoch`, `EthLib.Consensus.Store.getCurrentSlot`, `EthLib.Consensus.computeSlotAtTimeMs`, `EthLib.Consensus.computeEpochAtSlot`), with `Lantern.Reference.GetCurrentStoreEpoch.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_get_current_store_epoch.Equal`): `Lantern.X86_64.lantern_get_current_store_epoch.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 9`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_get_current_store_epoch.Equal`): `Lantern.ARM64.lantern_get_current_store_epoch.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 10`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_get_current_store_epoch.Equal`): `Lantern.RISCV64.lantern_get_current_store_epoch.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 10`, `stackBound = 0`).

## Function `lantern_get_ancestor`

The node itself when its slot is at most slot, else the ancestor of its parent.

### Signature

```
lantern_get_ancestor(store, node, slot, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | [`Store`](#type-store) |
| `node` | input | [`ForkChoiceNode`](#type-forkchoicenode) |
| `slot` | input | u64 |
| `out` | output | [`ForkChoiceNode`](#type-forkchoicenode) |

### Returns

- `LANTERN_OK` (0) with the ancestor in `out`.
- `LANTERN_INVALID_UNKNOWN_BLOCK` (33) if the walk needs a missing parent. All output bytes retain their original values.

### Caller must

- Use the linked fork and preset. Supply a valid store and a node of that store. The header must give the accessible store extent, the block table offset (2224) and a count that fits the extent at the preset's row stride.
- Supply an in-range starting index. Each parent index must be strictly smaller than its child index or the missing-parent sentinel (all bits set). On Gloas use valid payload codes (0 to 2) for the node and each available parent.
- Provide an eight-byte slot and readable node and writable output spans of eight bytes before Gloas or sixteen bytes on Gloas. Align arguments to eight bytes, keep spans in the address space and outside the stack, and separate writable spans from all other arguments, code and constants.
- Maintain the core calling convention and stable readable inputs through return. Give the call exclusive access to the output. Other calls may share immutable inputs.
- Treat addresses, stack geometry, the store, node and requested slot as public. The instruction path, memory accesses, result and status can reveal the walk. The caller controls invocation timing and disclosure.

### Function does

- Calls [`lantern_ancestor`](#function-lantern_ancestor) once. Returns the first node whose slot is at most the requested slot. Before Gloas the wrapper expands the index into a temporary node with pending status and copies the returned index only on success.
- On Gloas, returns the starting status if the node itself qualifies. Otherwise it returns the parent payload status recorded by the child on the final edge.

### Function never

- Modifies the store, node or slot, retains a pointer, or makes an OS call.

### Limits

- Visits at most the store's block count. The wrapper uses 64 bytes of stack before Gloas and 16 bytes on Gloas. Including the callee, the peak is 72 or 24 bytes on x86-64 and 64 or 16 bytes on ARM64 and RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_ancestor` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_get_ancestor` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `store`, `node`, `slot`, `out`.

### Proofs

- [x86_64](../../lean/Proofs/LanternProofs/X86_64/lantern_get_ancestor/Equal.lean) takes at most `36 + 8 * count` instructions including the walk.
- [arm64](../../lean/Proofs/LanternProofs/ARM64/lantern_get_ancestor/Equal.lean) takes at most `32 + 8 * count` instructions including the walk.
- [riscv64](../../lean/Proofs/LanternProofs/RISCV64/lantern_get_ancestor/Equal.lean) takes at most `40 + 7 * count` instructions including the walk.
- The [reference](../../lean/Reference/LanternReference/GetAncestor.lean) proves agreement with ETHLIB’s `Store.getAncestor` for represented stores. The machine proofs cover both node layouts, the linked callee, status, memory effects, stack restoration and instruction addresses.

## Function `lantern_get_checkpoint_block`

Compute the start slot of `epoch`, find the newest row matching `root`, then follow parents until a block at or before that slot is reached. Return that block's root. All inputs and the traversal are public.

### Signature

```
lantern_get_checkpoint_block(store, root, epoch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | [`Store`](#type-store) |
| `root` | input | Bytes32 |
| `epoch` | input | u64 |
| `out` | output | Bytes32 |

### Caller must

- Supply 8-byte-aligned, non-wrapping ranges for the entire store, the 32-byte root, the 8-byte epoch and the 32-byte writable result. Keep the result disjoint from every input.
- The store header records its byte extent at offset 0, block table offset 2224 at offset 264 and live count at offset 272. The live rows must fit. Each row is 576 bytes on mainnet and 328 on minimal. Its root, slot and parent index begin at offsets 0, 64 and 80. Each parent is either the all-ones sentinel or an earlier row.
- To compare with ETHLIB, the table and the ETHLIB store must represent the same blocks and parent links as defined by `Represents`.

### Returns

- `LANTERN_OK`: `out` holds the Root.
- `LANTERN_INVALID_UNKNOWN_BLOCK`: root is not in the store, or the walk leaves it.
- `LANTERN_INVALID_OVERFLOW`: the start slot of epoch does not fit. This check precedes root lookup, including for an empty store.
- Either error leaves the output untouched. Success writes exactly 32 bytes.

### Function does

- Read the epoch first, scan the live roots from newest to oldest and follow strictly decreasing parent indices to a block at or before the computed start slot.
- Publish the selected root only after the entire lookup succeeds.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), zero on ARM64 and RISC-V. There are no callees.
- For a live count of `n`, at most `24*n+22` steps on x86-64, `28*n+22` on ARM64 and `29*n+24` on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_checkpoint_block` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_get_checkpoint_block` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `store`, `root`, `epoch`, `out`.

### Proofs

- [GetCheckpointBlock.agrees](../../lean/Reference/LanternReference/GetCheckpointBlock.lean) proves agreement with `EthLib.Consensus.Store.getCheckpointBlock`. The [vectors](../../tests/generator/get_checkpoint_block.py) cover both presets and all forks.
- The registered statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_get_checkpoint_block/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_get_checkpoint_block/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_get_checkpoint_block/Statement.lean) cover the result, memory, ABI, step bounds and public traces. The [linked checker](../../tests/runner/check_get_checkpoint_block_linked.py) checks each public entry and resolves local RISC-V branches.
- The environment supplies mapped memory. The RISC-V model uses scalar Sail RAM. The x86-64 and ARM64 models omit the x87 control word and FPCR respectively.

## Function `lantern_get_weight`

get_attestation_score of the node with the justified checkpoint state, plus get_proposer_score when the boosted block descends from the node.

### Signature

```
lantern_get_weight(store, node, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | [`Store`](#type-store) |
| `node` | input | [`ForkChoiceNode`](#type-forkchoicenode) |
| `out` | output | u64: Gwei |

### Returns

- `LANTERN_OK`: `out` holds the Gwei.
- `LANTERN_NEED_JUSTIFIED_STATE`: the store's balances are not those of its justified checkpoint state.
- `LANTERN_INVALID_UNKNOWN_BLOCK`, `LANTERN_INVALID_OVERFLOW`: a spec failure of get_ancestor or of a sum.

### Function does

- get_attestation_score: the sum of `effective_balance` over the entries with `STORE_ACTIVE_UNSLASHED`, a latest message, no `STORE_EQUIVOCATING`, and is_ancestor(latest message node, node).
- Gloas: 0 for an empty or full node of the previous slot (is_previous_slot_payload_decision). A message counts when is_supporting_vote holds: its node, with the payload status of `STORE_PAYLOAD_PRESENT` when its block is before the message's slot (get_supported_node), descends from the node, or is the node's block with the same status or a pending node. A message whose supported node is a removed full node, or below one (gloas optimistic-sync.md), counts for no node.
- Gloas: the proposer score counts when should_apply_proposer_boost holds and the boosted block's pending node descends from the node: the boosted node is not removed, and its parent is from an earlier slot than the one before it, or the parent is not weak (is_head_weak, with `STORE_BOOST_COMMITTEE`), or no other block by the parent's proposer in the parent's slot met the payload committee deadline.
- Returns `LANTERN_NEED_JUSTIFIED_STATE`, before any change, when the store's `balances_checkpoint` is not its `justified_checkpoint`; the caller then passes that checkpoint state to lantern_store_justified_checkpoint_state and calls again.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 32 bytes on x86-64 (return address included), 32 bytes on ARM64, 32 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_weight` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_get_weight` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `store`, `node`, `out`.

## Function `lantern_get_filtered_node_tree`

The nodes of the justified node's subtree on a branch whose leaf has the store's justified and finalized checkpoints.

### Signature

```
lantern_get_filtered_node_tree(store, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | `Store` |
| `scratch` | scratch | `Scratch` |
| `out` | output | `IndexList`; gloas: [`ForkChoiceNodeList`](#type-forkchoicenodelist); its `size` set by the caller |

### Returns

- `LANTERN_OK`: `out` holds the nodes, in ascending order; gloas: for each block in index order, its empty, full and pending nodes that are in the tree.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short, or `out` has too little room.
- `LANTERN_INVALID_UNKNOWN_BLOCK`, `LANTERN_INVALID_OVERFLOW`: a spec failure of get_voting_source, get_checkpoint_block or a sum.

### Caller must

- Keep `out` apart from `scratch`.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Marks the subtree in index order (a parent comes before its children), then runs filter_node_tree for all its nodes at once in reverse order: a node with children is in the tree when a child is; a leaf when its voting source and finalized checkpoint block agree with the store.
- Gloas: the tree starts at the justified block's pending node. A pending node's children are its empty node and, when the payload is verified and not `INVALIDATED`, its full node; an empty or full node's children are the pending nodes of the blocks whose `parent_payload` is its status. A pending node is in the tree when its empty or full node is.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.
- Scratch: S(1), with n the node count of the store.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_filtered_node_tree` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_get_filtered_node_tree` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `store`, `scratch`, `out`.

## Function `lantern_get_head`

From the justified node, the child of greatest (weight, root) among the viable nodes, until a node has no viable child.

### Signature

```
lantern_get_head(store, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | [`Store`](#type-store) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | [`ForkChoiceNode`](#type-forkchoicenode) |

### Returns

- `LANTERN_OK`: `out` holds the head node.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short.
- `LANTERN_NEED_JUSTIFIED_STATE`: the store's balances are not those of its justified checkpoint state.
- `LANTERN_INVALID_UNKNOWN_BLOCK`, `LANTERN_INVALID_OVERFLOW`: a spec failure of lantern_get_filtered_node_tree or get_weight.

### Caller must

- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Reads the tree of lantern_get_filtered_node_tree.
- The weights of all nodes at once: each counted latest message (as get_attestation_score counts it) adds its `effective_balance` to its node, and get_proposer_score to the proposer boost node (as get_weight adds it); then, from the last node to the first, each node adds its weight to its parent's. A parent comes before its children, so each node then holds the sum over its subtree: get_weight of the node, as is_ancestor(latest message node, node) holds exactly for the messages of its subtree. A sum past 2^64 - 1, or a failure of the boost's get_proposer_score or node, is the result of the first child whose weight it is.
- Compares roots as byte strings, first byte first.
- Gloas: the walk starts at the justified block's pending node; a pending node's children are its empty and full nodes, keyed by (weight, root, get_payload_status_tiebreaker), with weight 0 for a node of the previous slot (is_previous_slot_payload_decision), where should_extend_payload decides the full node's tiebreaker. The weights of each block's pending, empty and full nodes come from lantern_weights. With no viable node, the head is the justified block's empty node.
- Returns `LANTERN_NEED_JUSTIFIED_STATE`, before any change, when the store's `balances_checkpoint` is not its `justified_checkpoint`; the caller then passes that checkpoint state to lantern_store_justified_checkpoint_state and calls again.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 32 bytes on x86-64 (return address included), 32 bytes on ARM64, 32 bytes on RISC-V.
- Scratch: S(2), with n the node count of the store; gloas: S(4).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_head` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_get_head` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `store`, `scratch`, `out`.

## Function `lantern_on_tick`

on_tick_per_slot at the start of each slot up to the slot of time_ms, then at time_ms.

### Signature

```
lantern_on_tick(store, time_ms, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | state | [`Store`](#type-store) |
| `time_ms` | input | u64: the time in milliseconds |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- Returns `LANTERN_OK`. If either the requested time or the stored time precedes genesis, the function writes `LANTERN_INVALID_OVERFLOW` to `result` and leaves the whole store unchanged. Otherwise it writes `LANTERN_VALID`.

### Caller must

- Supply three separate, eight-byte-aligned buffers. The store's leading u64 gives its accessible byte count, at least 2,224 bytes. The slot duration at offset 416 must be positive. The time and result buffers hold one u64 each.

### Function does

- Set the clock to the requested time, including a backward move that stays at or after genesis.
- Clear the proposer boost root exactly when the target slot exceeds the stored slot.
- On crossing a forward epoch boundary, compare each unrealized checkpoint to its realized counterpart. Copy the epoch and root together only for a strictly newer epoch.
- Preserve every other byte. These updates have the same effect as visiting all skipped slots and then the requested time. The first boundary already applies every promotion that later boundaries could make.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- The leaf uses at most 64 modeled instructions including return. Its stack bound is eight bytes for the x86-64 return address and zero on ARM64 and RISC-V.
- The store and requested time are public. Control flow and division latency may depend on them. Callers must account for public inputs, invocation timing and use of results.

### Verification

`Lantern.Reference.OnTick` relates the layout to ETHLIB's `Store.onTick`. The proof of the skipped-slot rule uses induction on `Store.catchUp` for arbitrary stores. The same result holds for both presets and every fork from Phase 0 through Gloas.

Each `LanternProofs.<ISA>.lantern_on_tick.Equal` module supplies `equal`, `publicTrace`, `controlTrace` and `nonVacuity`. The linker check covers the fork selector, argument setup, call targets, return paths and body bytes. See the [clock benchmark](../../bench/README.md#fork-choice-clock).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_on_tick` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_on_tick` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `store`, `time_ms`, `result`.

## Function `lantern_on_block`

The on_block of the object's fork, with is_data_available and get_pow_block given by the caller.

### Signature

```
lantern_on_block(store, signed_block, state, options, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | state | `Store` |
| `signed_block` | input | `SignedBeaconBlock` |
| `state` | state | `BeaconState`: a copy of the post-state of the block's parent, which becomes the block's post-state |
| `options` | input | `BlockOptions` |
| `scratch` | scratch | `Scratch` |
| `result` | output | `Result` |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID` when the block is in the store, or the first failed check: `LANTERN_INVALID_UNKNOWN_BLOCK` (parent), `LANTERN_INVALID_PARENT_PAYLOAD`, `LANTERN_INVALID_FUTURE_SLOT`, `LANTERN_INVALID_NOT_FINALIZED`, `LANTERN_INVALID_DATA_UNAVAILABLE`, a check of lantern_state_transition, `LANTERN_INVALID_MERGE_BLOCK`, a code of on_payload_attestation_message for a payload attestation of the body (gloas), or a spec failure of get_head, get_ancestor or compute_pulled_up_tip.
- `LANTERN_BUFFER_TOO_SMALL`: the store has no room for a node (gloas: or fewer `StoreValidator` entries than `state` has validators), scratch is short, or lantern_state_transition needs room in `state`. Nothing is changed.
- `LANTERN_NEED_JUSTIFIED_STATE`: the store's balances are not those of its justified checkpoint state. Nothing is changed.

### Caller must

- Deneb to fulu: pass in `options.data_available` the value of lantern_is_data_available for the block's blobs and proofs (deneb, electra: `retrieve_blobs_and_proofs` is the caller's) or column sidecars (fulu: `retrieve_column_sidecars` is the caller's), or 0 when they cannot be retrieved.
- Bellatrix: pass in `options.pow_block` the PowBlock of get_pow_block(body.execution_payload.parent_hash) and in `options.pow_parent` that of its parent_hash, each 0 when the execution layer has none.
- Pass in `options.payload_status` the execution engine's answer for the payload: `VALID`, `NOT_VALIDATED` for an optimistic import, or `INVALIDATED`.
- Keep `state` as `store.block_states[block_root]` when the call adds a node; a known block adds none and leaves `state` unchanged.
- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- A known root returns `LANTERN_VALID` before any other step.
- Before gloas: a parent whose payload is `INVALIDATED` fails with `LANTERN_INVALID_PARENT_PAYLOAD` (optimistic-sync.md: "The parent of the block MUST NOT have an `INVALIDATED` execution payload").
- Gloas: get_parent_payload_status is `FULL` when the bid's `parent_block_hash` is the parent's `block_hash`, else `EMPTY`; a `FULL` parent whose payload is not verified fails with `LANTERN_INVALID_PARENT_PAYLOAD` (is_payload_verified).
- verify_and_notify_new_payload is true when `options.payload_status` is not `INVALIDATED`.
- lantern_state_transition gets `options.slots_done` as its `slots_done`.
- Runs state_transition with validate_result, then get_head before adding the block, then computes compute_pulled_up_tip's process_justification_and_finalization on `state` and restores the four fields it changes.
- Then writes in spec order: the node, record_block_timeliness, update_proposer_boost_root, update_checkpoints, and compute_pulled_up_tip's updates. Gloas: the node's PTC votes start empty, and notify_ptc_messages records the votes of the body's payload attestations before update_proposer_boost_root; lantern_on_block runs its checks before any change.
- Before gloas, the node keeps `body.execution_payload.block_hash` and `parent_hash` (zero hashes before bellatrix) and `options.payload_status`. A `VALID` block makes its `NOT_VALIDATED` ancestors `VALID`, as a transition to `VALID` does.
- Gloas: the node keeps the bid's `block_hash` and `parent_block_hash`, `parent_payload`, `payload_parent`, `payload_verified` 0 and `payload_status` `NOT_VALIDATED`: the payload comes with its envelope, through lantern_on_execution_payload_envelope.
- Gloas record_block_timeliness: bit `ATTESTATION_TIMELINESS_INDEX` with the attestation due time of gloas, bit `PTC_TIMELINESS_INDEX` with the payload attestation due time, both 0 when the block is not of the current slot. update_proposer_boost_root reads the first bit.
- Gloas: when it sets the proposer boost, the members of the committees of the parent's slot in the pre-state get `STORE_BOOST_COMMITTEE` (every other entry loses it) when the parent is from the previous slot, for is_head_weak of should_apply_proposer_boost.
- Deneb to fulu: asserts `options.data_available` after the finalized checks. Gloas checks data availability with the envelope.
- Bellatrix: after state_transition, runs lantern_validate_merge_block when lantern_is_merge_transition_block holds for the parent's state and the body; it reads that before the state changes.
- Returns `LANTERN_NEED_JUSTIFIED_STATE`, before any change, when the store's `balances_checkpoint` is not its `justified_checkpoint`; the caller then passes that checkpoint state to lantern_store_justified_checkpoint_state and calls again.
- Makes every check before it changes `store`, so a call that fails a spec check leaves `store` unchanged ("Invalid calls to handlers must not modify store").

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own including return address on x86-64 is 480 bytes on x86-64, 448 bytes on ARM64 and 464 bytes on RISC-V before Gloas. For Gloas it is 512 bytes on x86-64, 480 bytes on ARM64 and 496 bytes on RISC-V.
- Scratch: that of lantern_state_transition, and S(2) with n the node count of the store, for get_head; gloas: S(4) for get_head.
- Gloas: one more list of L(n) at the end, with n the validators of `state` before the block, for the members of the committees; and at least S(4) of them, for lantern_boost_committee. The store has a `StoreValidator` entry for each of those validators.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_on_block` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_on_block` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `store`, `signed_block`, `state`, `options`, `scratch`, `result`.

## Function `lantern_on_execution_payload_envelope`

The on_execution_payload_envelope of gloas: verifies an envelope against its block's state and records its payload as verified.

### Signature

```
lantern_on_execution_payload_envelope(store, signed_envelope, state, options, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | state | `Store` |
| `signed_envelope` | input | `SignedExecutionPayloadEnvelope` |
| `state` | input | `BeaconState`: `store.block_states[envelope.beacon_block_root]` |
| `options` | input | `BlockOptions`: `payload_status` and `data_available` |
| `scratch` | scratch | `Scratch` |
| `result` | output | `Result` |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID` when the store records the payload, or the first failed check: `LANTERN_INVALID_UNKNOWN_BLOCK` (the beacon block root), `LANTERN_INVALID_PARENT_PAYLOAD`, `LANTERN_INVALID_DATA_UNAVAILABLE`, or a code of lantern_verify_execution_payload_envelope.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short. Nothing is changed.

### Caller must

- Pass in `options.data_available` the answer of is_data_available for the block (`retrieve_column_sidecars_and_kzg_commitments` is the caller's), 0 when the data cannot be retrieved.
- Pass in `options.payload_status` the execution engine's answer for the payload: `VALID`, `NOT_VALIDATED` for an optimistic import, or `INVALIDATED`.
- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Asserts that the root is in the store, then that the node of the block's `payload_parent` is not `INVALIDATED` (gloas optimistic-sync.md: "The payload the block builds on, `bid.parent_block_hash`, MUST NOT be `INVALIDATED`"), then `options.data_available`, then lantern_verify_execution_payload_envelope.
- store.payloads[root] = envelope: sets the node's `payload_verified`. A node whose `payload_status` is `NOT_VALIDATED` takes `options.payload_status`; a `VALID` payload makes the `NOT_VALIDATED` nodes along `payload_parent` `VALID`, as a transition to `VALID` does.
- The store keeps no envelope: the caller keeps it, as it keeps the block states.
- Makes every check before it changes `store`, so a call that fails a spec check leaves `store` unchanged ("Invalid calls to handlers must not modify store").

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 160 bytes on ARM64, 160 bytes on RISC-V.
- Scratch: that of lantern_verify_execution_payload_envelope.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_on_execution_payload_envelope` in the object of gloas, with `_` before it on macOS; `lantern_on_execution_payload_envelope` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `store`, `signed_envelope`, `state`, `options`, `scratch`, `result`.

## Function `lantern_verify_execution_payload_envelope`

The verify_execution_payload_envelope of gloas, with the execution engine's answer given by the caller.

### Signature

```
lantern_verify_execution_payload_envelope(state, signed_envelope, options, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState`: the post-state of the envelope's block |
| `signed_envelope` | input | `SignedExecutionPayloadEnvelope` |
| `options` | input | `BlockOptions`: `payload_status` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | `Scratch` |
| `result` | output | `Result` |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID` when every check holds, `LANTERN_INVALID_PAYLOAD` when `options.payload_status` is `INVALIDATED`, `LANTERN_INVALID_OVERFLOW` when compute_time_at_slot does not fit, `LANTERN_INVALID_VALIDATOR_INDEX` when the signer is not in the state, else `LANTERN_INVALID_ENVELOPE` for the first other failed check.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short.

### Caller must

- Pass in `options.payload_status` the execution engine's answer to verify_and_notify_new_payload of the envelope's NewPayloadRequest.
- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Checks in the spec's order: lantern_verify_execution_payload_envelope_signature; the root of `state.latest_block_header` with `state_root` set to lantern_state_root of `state` (with the config's `StateCache`) is `beacon_block_root`; `parent_beacon_block_root`; the bid's `builder_index`, `prev_randao`, `gas_limit`, `block_hash` and `execution_requests_root`; `slot_number`, `parent_hash` against `latest_block_hash`, `timestamp`; the root of `payload.withdrawals` against that of `state.payload_expected_withdrawals`; then the execution engine's answer.
- The roots of the two withdrawal lists come from standalone copies at the end of scratch.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 272 bytes on x86-64 (return address included), 272 bytes on ARM64, 272 bytes on RISC-V.
- Scratch: S(0), and at its end 24 + `Withdrawal__mem` bytes for each Withdrawal of the longer of `payload.withdrawals` and `state.payload_expected_withdrawals`; callees get the front part.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_verify_execution_payload_envelope` in the object of gloas, with `_` before it on macOS; `lantern_verify_execution_payload_envelope` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `signed_envelope`, `options`, `config`, `scratch`, `result`.

## Function `lantern_on_payload_attestation_message`

The on_payload_attestation_message of gloas: records the vote of a PTC member for the payload of a block.

### Signature

```
lantern_on_payload_attestation_message(store, ptc_message, is_from_block, state, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | state | `Store` |
| `ptc_message` | input | `PayloadAttestationMessage` |
| `is_from_block` | input | u64: 1 or 0 |
| `state` | input | `BeaconState`: `store.block_states[data.beacon_block_root]` |
| `scratch` | scratch | `Scratch` |
| `result` | output | `Result` |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID` when the votes are recorded or the message's slot is not its block's, or the first failed check: `LANTERN_INVALID_UNKNOWN_BLOCK`, `LANTERN_INVALID_PTC_SLOT` (get_ptc), `LANTERN_INVALID_PAYLOAD_ATTESTATION` (not a PTC member; from the wire, not the current slot or a bad signature).
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short. Nothing is changed.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- `data.slot` other than the block's slot returns `LANTERN_VALID` and changes nothing, as the spec returns early.
- Each position of the validator in get_ptc(state, data.slot) takes the vote: the bit of `timeliness_set` and `availability_set`, and `payload_present` and `blob_data_available` as the value bits.
- From the wire: the signature check is is_valid_indexed_payload_attestation of the one index, with the store config's `PubkeyCache`.
- Makes every check before it changes `store`, so a call that fails a spec check leaves `store` unchanged ("Invalid calls to handlers must not modify store").

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 240 bytes on x86-64 (return address included), 240 bytes on ARM64, 240 bytes on RISC-V.
- Scratch: `PAM_SCRATCH` bytes: `LANTERN_SCRATCH_FIXED`, the IndexedPayloadAttestation of the one index at the end, and 72 bytes for is_valid_indexed_payload_attestation.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_on_payload_attestation_message` in the object of gloas, with `_` before it on macOS; `lantern_on_payload_attestation_message` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `store`, `ptc_message`, `is_from_block`, `state`, `scratch`, `result`.

## Function `lantern_validate_merge_block`

Checks the first Bellatrix payload against the terminal block hash override or the proof-of-work chain.

### Signature

```
lantern_validate_merge_block(block, pow_block, pow_parent, config) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `block` | input | `BeaconBlock` |
| `pow_block` | input | `PowBlock` of get_pow_block(block.body.execution_payload.parent_hash), or 0 for None |
| `pow_parent` | input | `PowBlock` of get_pow_block(pow_block.parent_hash), or 0 for None |
| `config` | input | `Config`: TERMINAL_TOTAL_DIFFICULTY, TERMINAL_BLOCK_HASH and TERMINAL_BLOCK_HASH_ACTIVATION_EPOCH |

### Returns

- `LANTERN_OK`: every check holds.
- `LANTERN_INVALID_MERGE_BLOCK`: a check fails, a PoW block is None, or a PoW block's hash is not the one asked for.

### Caller must

- Supply the store's 1,928-byte `config` from lantern_get_forkchoice_store and a decoded Bellatrix block. All present buffers are borrowed, stable, public, 8-byte aligned and readable without address wrap. They may overlap.
- The caller knows the block extent independently of the two relative offsets. The body offset at byte 88 is at least 104. The payload offset within the body is at byte 448 on mainnet or 392 on minimal and is at least 464 or 408 respectively. Both offsets are multiples of eight and the block extent covers their sum plus the 544-byte fixed payload.
- Each non-null PoW pointer identifies a 96-byte record. The block hash, parent hash and little-endian total difficulty occupy 32 bytes each.

### Function does

- With a nonzero override, checks that the slot divided by slots per epoch reaches the activation epoch and that the payload's parent hash equals the override. No PoW record is read on this path.
- Otherwise requires both records and checks both hash links. A wrong key acts as a missing lookup. The terminal total difficulty must reach the configured threshold and the parent's difficulty must be strictly lower. Both comparisons start at the most significant 64-bit limb.
- The Lean reference relates these lookups and both presets to pinned ETHLIB `validateMergeBlock`. The implementation inlines the terminal check. All paths return without writing memory.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- The x86-64 return address occupies 8 bytes. ARM64 and RISC-V use no stack. The proof bounds execution by 92, 86 and 70 instructions respectively.
- The linked bodies occupy 474 bytes on x86-64, 436 on ARM64 and 352 on RISC-V. On Linux x86-64, an AMD EPYC 4345P pinned to CPU 12 ran all 848 mainnet vectors in order 5,000 times per sample. After warmup, 12 pairs in old/new/new/old order gave median times of 5.35 ns per call for the framed version and 4.34 ns after inlining. The median paired saving was 1.02 ns with a median absolute deviation of 0.038 ns. This measurement covers that CPU and workload only.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_validate_merge_block` in the object of bellatrix, with `_` before it on macOS; `lantern_validate_merge_block` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `block`, `pow_block`, `pow_parent`, `config`.

## Function `lantern_is_valid_terminal_pow_block`

block.total_difficulty >= TERMINAL_TOTAL_DIFFICULTY and parent.total_difficulty < TERMINAL_TOTAL_DIFFICULTY, as Uint256.

### Signature

```
lantern_is_valid_terminal_pow_block(block, parent, config, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `block` | input | `PowBlock` |
| `parent` | input | `PowBlock` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `out` | output | u64: 1 or 0 |

### Returns

- `LANTERN_OK`, always: `out` is 1 or 0.

### Caller must

- `block` and `parent` are 8-byte aligned, non-wrapping 96-byte `PowBlock` buffers (`block % 8 = 0`, `Fits block 96`, `parent % 8 = 0`, `Fits parent 96`), with `total_difficulty` (`Uint256`: 32 bytes, little endian) at byte offset `64`.
- `config` is an 8-byte aligned, non-wrapping 1928-byte [`Config`](helpers.md#type-config) buffer (`config % 8 = 0`, `Fits config 1928`), with `TERMINAL_TOTAL_DIFFICULTY` (`Uint256`: 32 bytes, little endian) at byte offset `952`.
- `out` is a writable, 8-byte aligned, non-wrapping 8-byte `u64` output buffer (`out % 8 = 0`, `Fits out 8`), disjoint from `block`, `parent`, and `config` (`Apart`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Calls `lantern_u256_lo(block + 64, config + 952)` and `lantern_u256_lo(parent + 64, config + 952)` (`callees := ["lantern_u256_lo"]`), computes `(!block_lo) && parent_lo` matching `EthLib.Consensus.ForkChoice.Handlers.isValidTerminalPowBlock` (`expectedValid_eq_u256Lo`), writes `1` or `0` as an 8-byte little-endian `u64` to `out`, leaves all other non-stack memory unchanged, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 72 bytes on x86-64 (return address included), 64 bytes on ARM64, 64 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_is_valid_terminal_pow_block` in the object of bellatrix, with `_` before it on macOS; `lantern_is_valid_terminal_pow_block` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `block`, `parent`, `config`, `out`.

### Reference

- `lean/Reference/LanternReference/IsValidTerminalPowBlock.lean`: `Lantern.Reference.IsValidTerminalPowBlock.spec` backed by `ImportedEthLib` (`EthLib.Consensus.ForkChoice.Handlers.isValidTerminalPowBlock`, `expectedValid_eq_u256Lo`), with `Lantern.Reference.IsValidTerminalPowBlock.capacity` (`CapacityRulesOutTooSmall`) and `callees := ["lantern_u256_lo"]`.

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_is_valid_terminal_pow_block.Equal`): `Lantern.X86_64.lantern_is_valid_terminal_pow_block.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 75`, `stackBound = 72`).
- **ARM64** (`LanternProofs.ARM64.lantern_is_valid_terminal_pow_block.Equal`): `Lantern.ARM64.lantern_is_valid_terminal_pow_block.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 83`, `stackBound = 64`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_is_valid_terminal_pow_block.Equal`): `Lantern.RISCV64.lantern_is_valid_terminal_pow_block.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 96`, `stackBound = 64`).

## Function `lantern_validate_on_attestation`

The asserts of validate_on_attestation.

### Signature

```
lantern_validate_on_attestation(store, attestation, is_from_block) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | [`Store`](#type-store) |
| `attestation` | input | `Attestation` |
| `is_from_block` | input | u64: 1 or 0 |

### Returns

- `LANTERN_OK`: every check holds.
- `LANTERN_INVALID_ATTESTATION_TARGET`: the target epoch is not the current or previous epoch (when `is_from_block` is 0), not the epoch of the slot, or the target root is not the checkpoint block of the head vote.
- `LANTERN_INVALID_UNKNOWN_BLOCK`: the target root or the head vote is not in the store.
- `LANTERN_INVALID_ATTESTATION_SLOT`: the head vote's block is after the attestation's slot.
- `LANTERN_INVALID_FUTURE_SLOT`: the current slot is not after the attestation's slot.
- `LANTERN_INVALID_OVERFLOW`: a slot sum does not fit.
- `LANTERN_INVALID_ATTESTATION`: gloas: `data.index` is above 1, is 1 for a block of the attestation's slot, or is 1 when the block's payload is not verified.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 16 bytes on x86-64 (return address included), 16 bytes on ARM64, 16 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_validate_on_attestation` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_validate_on_attestation` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `store`, `attestation`, `is_from_block`.

## Function `lantern_store_target_checkpoint_state`

The base state advanced to the start slot of the target epoch, when it is before it.

### Signature

```
lantern_store_target_checkpoint_state(state, target, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState`: a copy of `store.block_states[target.root]` |
| `target` | input | `Checkpoint` |
| `config` | input | `Config` |
| `scratch` | scratch | `Scratch` |
| `result` | output | `Result` |

### Returns

- As lantern_process_slots; `LANTERN_INVALID_OVERFLOW` when the start slot does not fit.

### Caller must

- Keep `state` as `store.checkpoint_states[target]`. The spec skips the call when the target is already there.
- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.
- `config` is the store's copy, made by lantern_get_forkchoice_store.

### Function does


### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 32 bytes on x86-64 (return address included), 32 bytes on ARM64, 32 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_store_target_checkpoint_state` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_store_target_checkpoint_state` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `target`, `config`, `scratch`, `result`.

## Function `lantern_on_attestation`

validate_on_attestation, then the attesting indices of the target state, is_valid_indexed_attestation, and update_latest_messages.

### Signature

```
lantern_on_attestation(store, attestation, is_from_block, target_state, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | state | `Store` |
| `attestation` | input | `Attestation` |
| `is_from_block` | input | u64: 1 or 0 |
| `target_state` | input | `BeaconState`: `store.checkpoint_states[attestation.data.target]` |
| `scratch` | scratch | `Scratch` |
| `result` | output | `Result` |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, a code of lantern_validate_on_attestation, `LANTERN_INVALID_ATTESTATION` when the indexed attestation is not valid, or a failure of get_attesting_indices.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short, or an attesting index has no `StoreValidator` entry. The store is unchanged.

### Caller must

- Call lantern_validate_on_attestation first and make the target state only when it returns `LANTERN_OK`.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- update_latest_messages: for each attesting index without `STORE_EQUIVOCATING`, sets the latest message to (target epoch, head vote node) when there is none or the target epoch is greater.
- Gloas: the latest message holds `data.slot` in place of the target epoch, compared the same way, and `payload_present` (`data.index` is 1) as `STORE_PAYLOAD_PRESENT`.
- Makes every check before it changes `store`, so a call that fails a spec check leaves `store` unchanged ("Invalid calls to handlers must not modify store").

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.
- Scratch: S(8) + `FC_ATTEST_EXTRA`, with n the validators of `target_state`.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_on_attestation` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_on_attestation` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `store`, `attestation`, `is_from_block`, `target_state`, `scratch`, `result`.

## Function `lantern_on_attester_slashing`

Marks the indices common to both attestations of a valid slashing as equivocating.

### Signature

```
lantern_on_attester_slashing(store, attester_slashing, state, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | state | `Store` |
| `attester_slashing` | input | `AttesterSlashing` |
| `state` | input | `BeaconState`: `store.block_states[store.justified_checkpoint.root]` |
| `scratch` | scratch | `Scratch` |
| `result` | output | `Result` |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, or `LANTERN_INVALID_ATTESTER_SLASHING` when the data are not slashable or an indexed attestation is not valid.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short, or a common index has no `StoreValidator` entry. The store is unchanged.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Makes every check before it changes `store`, so a call that fails a spec check leaves `store` unchanged ("Invalid calls to handlers must not modify store").

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.
- Scratch: S(7).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_on_attester_slashing` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_on_attester_slashing` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `store`, `attester_slashing`, `state`, `scratch`, `result`.

## Function `lantern_get_proposer_head`

The get_proposer_head of the object's fork: the parent of a late, weak head when a single slot reorg is safe, else the head.

### Signature

```
lantern_get_proposer_head(store, head, slot, head_state, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | `Store` |
| `head` | input | [`ForkChoiceNode`](#type-forkchoicenode) |
| `slot` | input | u64 |
| `head_state` | input | `BeaconState`: `store.block_states` of the head |
| `scratch` | scratch | `Scratch` |
| `out` | output | [`ForkChoiceNode`](#type-forkchoicenode) |

### Returns

- `LANTERN_OK`: `out` holds the node.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short.
- `LANTERN_NEED_JUSTIFIED_STATE`: the store's balances are not those of its justified checkpoint state.
- `LANTERN_INVALID_UNKNOWN_BLOCK`: the head's parent is not in the store, or a walk leaves it.
- `LANTERN_INVALID_PROPOSER_BOOST`: the head holds the proposer boost.
- `LANTERN_INVALID_OVERFLOW`, `LANTERN_INVALID_VALIDATOR_INDEX`: a spec failure of a sum, or an equivocating committee member that the justified state lacks.

### Caller must

- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Builds a stack query for the head and parent. Passes a separate score slot to `lantern_attestation_score` and consumes it only on success.
- Passes the cached total and the applicable configuration percentage by address to `lantern_committee_fraction`. Reads the stack result only on success.
- Computes every condition, as the spec does, before it decides; is_head_weak reads the committees of `head_state` and the `effective_balance` of the store's entries.
- Before fulu: the reorg also needs shuffling_stable: slot % SLOTS_PER_EPOCH != 0.
- head_late reads bit `ATTESTATION_TIMELINESS_INDEX` of `timely`.
- Gloas: the head and parent weights are the scores of their pending nodes; the answer is the head node as given, or (parent, the head block's get_parent_payload_status).
- Returns `LANTERN_NEED_JUSTIFIED_STATE`, before any change, when the store's `balances_checkpoint` is not its `justified_checkpoint`; the caller then passes that checkpoint state to lantern_store_justified_checkpoint_state and calls again.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 144 bytes on ARM64, 144 bytes on RISC-V.
- Scratch: S(3), with n the validators of `head_state`.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_proposer_head` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_get_proposer_head` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `store`, `head`, `slot`, `head_state`, `scratch`, `out`.

## Function `lantern_store_payload_status`

A later answer of the execution engine for the payload of a node: `NOT_VALIDATED` to `VALID`, or `NOT_VALIDATED` to `INVALIDATED` (optimistic-sync.md, Transitioning between `VALID`, `INVALIDATED` and `NOT_VALIDATED`).

### Signature

```
lantern_store_payload_status(store, node, payload_status, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | state | `Store` |
| `node` | input | u64 |
| `payload_status` | input | u64: `PAYLOAD_STATUS_VALID` or `PAYLOAD_STATUS_INVALIDATED` |
| `result` | output | `Result` |

### Caller must

- Pass 8-byte-aligned pointers to non-wrapping ranges. The store is readable throughout its recorded extent, with writable payload status words on live rows. The other arguments point to 8-byte words. Keep the store separate from the inputs and the result separate from all three. The two inputs may alias.
- The header records the extent at byte 0, the block table offset of 2224 at byte 264 and the live count at byte 272. Live rows must fit. Each row is 576 bytes on mainnet and 328 on minimal. The payload status is at byte 208 and the payload parent at byte 264. A parent is either the all-ones sentinel or a strictly earlier row.
- For comparison with ETHLIB, supply an optimistic store that represents the pending roots and payload chains as defined by `Projection`. A pending row cannot have an already invalidated payload parent. The machine result and frame guarantees apply independently of this projection.

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, or `LANTERN_INVALID_UNKNOWN_BLOCK` when node is not below the node count; then the store is unchanged.

### Function does

- A node that is not `NOT_VALIDATED`, or another payload_status, changes nothing: the spec leaves `VALID` to `INVALIDATED` and back to the user.
- `VALID`: the node and each `NOT_VALIDATED` node along `payload_parent`, up to the first that is not, become `VALID`.
- `INVALIDATED`: the node and each `NOT_VALIDATED` node whose payload builds on an `INVALIDATED` one (its `payload_parent`) become `INVALIDATED`.
- Before gloas, `payload_parent` is `parent`, so these are the ancestors and the descendants.
- Finding the node from a `latestValidHash` is the caller's: `BlockNode.block_hash` holds each payload's hash.
- Makes every check before it changes `store`, so a call that fails a spec check leaves `store` unchanged ("Invalid calls to handlers must not modify store").

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

- At most `20*n+32` instructions on each ISA for a live count of `n`. The inputs, store contents and traversal are public. There are no callees.

### ABI

- Role: L0.
- Symbol: `lantern_store_payload_status`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `store`, `node`, `payload_status`, `result`.

### Proofs

- [StorePayloadStatus.agrees](../../lean/Reference/LanternReference/StorePayloadStatus.lean) proves agreement with the optimistic roots after ETHLIB's `onValidPayload` and `onInvalidatedPayload` operations. The [vectors](../../tests/generator/store_payload_status.py) exercise both presets, including absent nodes, decided rows, branches and disconnected payload chains.
- Registered statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_store_payload_status/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_store_payload_status/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_store_payload_status/Statement.lean) cover the result, store, frame, ABI, step bound and public traces. The [linked checker](../../tests/runner/check_store_payload_status_linked.py) binds the entry and the calls from `lantern_node_lvh` and `lantern_node_engine_read`.
- The environment supplies mapped memory. The RISC-V model uses scalar Sail RAM. The x86-64 and ARM64 models omit the x87 control word and FPCR respectively.

## Function `lantern_store_prune`

Drops each node that is neither the node of the store's finalized checkpoint nor a descendant of it. The spec keeps every block; a node of a long run cannot.

### Signature

```
lantern_store_prune(store, scratch) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | state | `Store` |
| `scratch` | scratch | bytes |

### Returns

- `LANTERN_OK`: the store holds the finalized node and its descendants.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short; the store is unchanged.
- `LANTERN_INVALID_UNKNOWN_BLOCK`: no node has the root of the finalized checkpoint; the store is unchanged.

### Caller must

- Supply exclusive, disjoint, 8-byte-aligned store and [scratch](helpers.md#type-scratch) buffers. Each size header gives the independently established accessible byte count. Scratch has at least the 8-byte size header. Smaller-than-required workspaces are accepted.
- Use the store layout for the selected preset. Nodes begin at byte 2224. The aligned validator array starts after the live nodes and fits in the store. Each parent is an earlier node or `NODE_NONE`. Each payload parent is a live index or `NODE_NONE`.
- Treat the graph, counts, votes, roots, capacities, padding and work bytes as public. The caller controls invocation timing and use of the result. No secret data may be placed in these buffers.

### Function does

- Looks up the finalized root from the end, comparing all 32 bytes. A match at the highest index wins. On an ordered store with unique live roots and a complete parent directory, the retention test agrees with the ETHLIB ancestor lookup at the finalized slot.
- Keeps the nodes in their order: the finalized node first, with `parent` `NODE_NONE`; each kept node's `parent` and `payload_parent` are new indices, `NODE_NONE` when that node is dropped.
- A `latest_node` of a dropped node becomes `NODE_NONE`; `latest_epoch` stays, so later messages compare with it as before.
- The dropped nodes are no descendants of the justified node, so get_head and get_weight give the same results.
- Makes every check before it changes `store`, so a call that fails a spec check leaves `store` unchanged ("Invalid calls to handlers must not modify store").

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.
- With `n` live nodes and `v` validators, scratch requires `1048600 + 8*n` bytes. The temporary index table ends at the largest multiple of eight within scratch. Both buffers remain unchanged on failure.
- Executes at most `128 + 512*n + 16*v` modeled instructions.

### ABI

- Role: L0.
- Symbol: `lantern_store_prune`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `store`, `scratch`.

## Function `lantern_is_data_available`

Deneb and electra: whether verify_blob_kzg_proof_batch holds for the blobs and proofs against the commitments. Fulu: whether every column sidecar is of the block (the hash_tree_root of its `signed_block_header.message` is `beacon_block_root`) and passes verify_data_column_sidecar, verify_data_column_sidecar_inclusion_proof and verify_data_column_sidecar_kzg_proofs.

### Signature

```
lantern_is_data_available(blob_kzg_commitments, blobs, proofs, settings, scratch, out) -> status      (deneb, electra)
lantern_is_data_available(beacon_block_root, sidecars, settings, config, scratch, out) -> status      (fulu)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `blob_kzg_commitments` | input | a standalone `BlobKZGCommitments` value of the block's body: an asm-crypto `KzgCommitmentList` |
| `blobs` | input | asm-crypto `BlobList`: the blobs of retrieve_blobs_and_proofs |
| `proofs` | input | asm-crypto `KzgProofList`: the proofs of retrieve_blobs_and_proofs |
| `beacon_block_root` | input | `Root`: the block's root |
| `sidecars` | input | `ColumnSidecars`: the value of retrieve_column_sidecars |
| `settings` | input | asm-crypto `KzgSettings` of the trusted setup |
| `config` | input | `Config` |
| `scratch` | scratch | `Scratch` |
| `out` | output | u64: 1 or 0 |

### Returns

- `LANTERN_OK`: `out` holds 1 or 0. A KZG input that does not decode gives 0, as the spec's exception makes on_block fail.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short.

### Caller must

- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.
- `config` is the store's copy, made by lantern_get_forkchoice_store.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own, deneb and electra: 32 bytes on x86-64 (return address included), 32 bytes on ARM64, 32 bytes on RISC-V.
- Stack of its own, fulu: 128 bytes on x86-64 (return address included), 128 bytes on ARM64, 128 bytes on RISC-V.
- Scratch: deneb and electra, `CRYPTO_KZG_SCRATCH` + n * `CRYPTO_KZG_SCRATCH_PER_ENTRY` of asm-crypto, with n the blobs; fulu, `DA_SCRATCH_FIXED` + n * `DA_SCRATCH_PER_BLOB`, with n the most commitments of one sidecar.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_is_data_available` in the object of deneb to fulu, with `_` before it on macOS; `lantern_is_data_available` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `blob_kzg_commitments`, `blobs`, `proofs`, `settings`, `scratch`, `out` in deneb and electra; `beacon_block_root`, `sidecars`, `settings`, `config`, `scratch`, `out` in fulu.

## Function `lantern_verify_data_column_sidecar`

The index, the commitment count against the blob limit of the epoch, and the column and proof counts (fulu); the index and the column count against the bid's commitments and the proofs (gloas).

### Signature

```
lantern_verify_data_column_sidecar(sidecar, config, out) -> status   (fulu)
lantern_verify_data_column_sidecar(sidecar, bid, out) -> status      (gloas)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `sidecar` | input | `DataColumnSidecar` |
| `config` | input | [`Config`](helpers.md#type-config); fulu only |
| `bid` | input | `ExecutionPayloadBid`: its `blob_kzg_commitments` are the spec's `kzg_commitments`; gloas only |
| `out` | output | u64: 1 or 0 |

### Function does

- Writes zero if the index is at least 128.
- For Fulu, requires a nonempty commitment list within the blob limit at the sidecar's epoch.
- Writes one if the checks pass and the column and proof counts both match the commitment count. Otherwise writes zero. Gloas uses the bid's commitments.

### Returns

- `LANTERN_OK`: `out` holds 1 or 0.

### Caller must

- Align each pointer to eight bytes and keep the eight writable output bytes separate from both inputs.
- Supply a sidecar header of 72 bytes for Fulu or 48 bytes for Gloas. Column, commitment and proof counts must each fit the 4,096-element limit.
- Supply 1,928 bytes of configuration for Fulu, with at most 32 schedule entries in strictly increasing epoch order. For Gloas, supply the 216-byte bid header.

- `config` is the store's copy, made by lantern_get_forkchoice_store (fulu).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own, fulu: 64 bytes on x86-64 (return address included), 128 bytes on ARM64, 128 bytes on RISC-V.
- Stack of its own, gloas: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_verify_data_column_sidecar` in the object of fulu and gloas, with `_` before it on macOS; `lantern_verify_data_column_sidecar` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `sidecar`, `config`, `out` in fulu; `sidecar`, `bid`, `out` in gloas.

### Proofs

The [reference](../../lean/Reference/LanternReference/VerifyDataColumnSidecar.lean) relates the header fields to ETHLIB's `verifyDataColumnSidecar`. Fulu uses the header slot and the preset to select the epoch and calls `lantern_get_blob_parameters` after the index and nonempty checks. Gloas compares the column and proof counts with the bid's commitment count. The Fulu bounds below include the callee and its return address. The x86-64 peak stack use is 72 bytes.

- The [x86-64 statements](../../tests/runner/lean/Registered/X86_64/lantern_verify_data_column_sidecar/Statement.lean) and [proofs](../../lean/Proofs/LanternProofs/X86_64/lantern_verify_data_column_sidecar/Equal.lean) cover `equal`, `publicTrace`, `controlTrace` and `nonVacuity` with at most 293 instructions on Fulu and 13 on Gloas.
- The [ARM64 statements](../../tests/runner/lean/Registered/ARM64/lantern_verify_data_column_sidecar/Statement.lean) and [proofs](../../lean/Proofs/LanternProofs/ARM64/lantern_verify_data_column_sidecar/Equal.lean) cover `equal`, `publicTrace`, `controlTrace` and `nonVacuity` with at most 244 instructions on Fulu and 16 on Gloas.
- The [RISC-V statements](../../tests/runner/lean/Registered/RISCV64/lantern_verify_data_column_sidecar/Statement.lean) and [proofs](../../lean/Proofs/LanternProofs/RISCV64/lantern_verify_data_column_sidecar/Equal.lean) cover `equal`, `publicTrace`, `controlTrace` and `nonVacuity` with at most 254 instructions on Fulu and 14 on Gloas.

## Function `lantern_verify_data_column_sidecar_kzg_proofs`

verify_cell_kzg_proof_batch of the commitments (the sidecar's in fulu, the bid's in gloas), the column index for each cell, the cells and the proofs.

### Signature

```
lantern_verify_data_column_sidecar_kzg_proofs(sidecar, settings, scratch, out) -> status        (fulu)
lantern_verify_data_column_sidecar_kzg_proofs(sidecar, bid, settings, scratch, out) -> status   (gloas)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `sidecar` | input | `DataColumnSidecar` |
| `bid` | input | `ExecutionPayloadBid`: its `blob_kzg_commitments` are the spec's `kzg_commitments`; gloas only |
| `settings` | input | asm-crypto `KzgSettings` of the trusted setup |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | u64: 1 or 0 |

### Returns

- `LANTERN_OK`: `out` holds 1 or 0; 0 when a commitment, cell or proof does not decode.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short.

### Caller must

- Pass a sidecar that verify_data_column_sidecar accepts.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Copies the four inputs into asm-crypto lists at the end of scratch and calls `crypto_kzg_verify_cell_kzg_proof_batch` with the front.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.
- Scratch: `DA_SCRATCH_FIXED` + n * `DA_SCRATCH_PER_BLOB`, with n the commitments of the sidecar (fulu) or the bid (gloas).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_verify_data_column_sidecar_kzg_proofs` in the object of fulu and gloas, with `_` before it on macOS; `lantern_verify_data_column_sidecar_kzg_proofs` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `sidecar`, `settings`, `scratch`, `out` in fulu; `sidecar`, `bid`, `settings`, `scratch`, `out` in gloas.

## Function `lantern_ancestor`

Find the first node on the parent path at or before the requested slot.

### Signature

```
lantern_ancestor(store, node, slot, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | [Store](#type-store) |
| `node` | input | Two u64 words holding a live node index and payload status |
| `slot` | input | u64 |
| `out` | output | Two u64 words holding the ancestor index and payload status |

### Returns

- `LANTERN_OK` when the walk reaches a node at or before the requested slot.
- `LANTERN_INVALID_UNKNOWN_BLOCK` if a required parent is missing. The output stays unchanged.

### Caller must

- Supply borrowed, readable inputs and a writable output disjoint from all inputs. Each pointer is 8-byte aligned and its range fits in the address space.
- Supply a Store whose byte extent covers all `n` live entries starting at offset 2224, with the preset's stride. The header gives that extent, offset and count.
- Use an earlier index for each live parent and the all-ones word for a missing parent.
- Use status 0, 1 or 2 for the node and each inherited payload. Before Gloas supply 2 (pending) for the node.

### Function does

- Follow parent indices while the current slot exceeds the request.
- Preserve the input status on an immediate hit. Otherwise return the last child's parent payload on Gloas and pending on earlier forks.

### Function never

- Writes outside the output or retains a pointer.
- Calls a function or the OS.

### Limits

- For `n` live entries the step bounds are `8*n+9` on x86-64, `8*n+10` on ARM64 and `7*n+11` on RISC-V.
- The stack uses 8 bytes on x86-64 for the return address and zero bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_ancestor`, local to its object.
- The core ABI in section 6 uses four pointers in the order `store`, `node`, `slot`, `out`.
- The status returns in rax, x0 or a0.

### Reference

- [Ancestor.spec](../../lean/Reference/LanternReference/Ancestor.lean) models the indexed walk. The `corresponds` theorem proves agreement with pinned ETHLIB `Store.getAncestor` for stores satisfying the root, slot and parent correspondence in `Represents`.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_ancestor/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_ancestor/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_ancestor/Statement.lean) cover the result, ABI, frame, accesses, stack, effects and termination. Each registration also checks both traces and non-vacuity.
- The path depends on public inputs. The loader supplies the linked bytes and the ISA profile.
- [Linked checks](../../tests/runner/check_ancestor_linked.py) bind the leaf and the public caller's fork-specific adapter. [Vectors](../../tests/runner/ancestor.c) exercise both presets across all forks.

## Function `lantern_attestation_score`

get_attestation_score of a node, with the store's balances.

### Signature

```
lantern_attestation_score(store, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | Pointer to the [Store](#type-store) containing justified balances and the live block directory |
| `query` | input | Pointer to two u64 words with the target byte offset from the first block and the payload selector |
| `out` | output | Pointer to one u64 score in Gwei |

The selector is 3 before Gloas. For Gloas, use 0 for empty, 1 for full or 2 for pending.
All inputs are public. The output is disjoint from both inputs. Every pointer is 8-byte aligned.

### Caller must

- Lend the store's full extent. Its block array starts at byte 2224. Its validator array starts on a word boundary at or after the end of the blocks and fits inside the extent.
- Select a live block at an exact row boundary. Each parent is missing or strictly earlier in the directory. Latest messages and payload parents refer to live rows or use the missing sentinel. Gloas parent edges encode payload status in the range 0 through 2.

### Returns

- `LANTERN_OK` writes the sum of the supporting effective balances to `out`.
- `LANTERN_INVALID_UNKNOWN_BLOCK` means a counted vote needs a missing ancestor.
- `LANTERN_INVALID_OVERFLOW` means the final sum exceeds u64. Unknown block takes precedence. Errors preserve the output.

### Function does

- Skips inactive, slashed and equivocating validators and rows without a latest message. Before Gloas it ignores invalidated blocks.
- On Gloas it excludes invalidated payload chains and invalid full votes. A message at or before its block slot supports the pending node. A later vote selects the full or empty node by its payload bit.
- Follows parents down to the target slot. A matching root counts for a pending target or the same payload status. Carries are retained while checking later votes.

### Function never

- Calls another function or makes an OS call.
- Writes outside the output or keeps a pointer after return.

### Limits

- Stack of its own is 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V.
- The instruction bound including return is 32 + validators × (64 + 10 × blocks).

### ABI

- Role L0. The symbol `lantern_attestation_score` is local to each fork object.
- The section 6 core ABI takes pointers in the order `store`, `query`, `out`. The only register result is status.

### Reference

- The [row reference](../../lean/Reference/LanternReference/AttestationScore.lean) models the optimistic projection. The [ancestry proof](../../lean/Reference/LanternReference/AttestationScore/Ancestry.lean) uses ETHLIB's block lookup and ancestor walk. The [agreement theorem](../../lean/Reference/LanternReference/AttestationScore/Agreement.lean) proves agreement with [ETHLIB getAttestationScore](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/ForkChoice/Head.lean#L200-L215) when the store directory has unique roots and represents the ETHLIB edges, and its projected votes group into the state's tally without a message lookup failure. This cache relation permits reordering votes and summing balances on the same node. Establishing it when constructing the store is a separate obligation.
- The [vectors](../../tests/generator/attestation_score.py) cover both presets, selectors, eligibility masks, invalidation, ancestor paths, missing blocks and overflow. The [Lean runner](../../tests/runner/lean/AttestationScoreVectors.lean) checks the reference. The [ABI runner](../../tests/runner/attestation_score.c) checks linked executions with guarded inputs and outputs.

### Proofs

- The expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_attestation_score/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_attestation_score/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_attestation_score/Statement.lean) cover equality, entry witnesses and two-run data and control traces.
- The [linked checker](../../tests/runner/check_attestation_score_linked.py) checks every leaf body and the query, score location and status branch at each call from `lantern_weight` and `lantern_get_proposer_head`.

## Function `lantern_boost_applies`

should_apply_proposer_boost after its first two checks: whether the boost applies when the boosted block's parent is from the previous slot.

### Signature

```
lantern_boost_applies(store, parent, scores, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | Pointer to a well-formed [Store](#type-store) with at least one live block |
| `parent` | input | Borrowed address of the parent in the store's live block array |
| `scores` | input | Pointer to two u64 words holding the reorg threshold and the pending score of the parent |
| `out` | output | Pointer to one u64 word |

### Caller must

- Align every pointer to 8 bytes. Provide the full accessible extent of the store, with the block array starting at byte 2224 and ending at or before the validator array. Both arrays must fit within the store.
- Keep the output disjoint from the entire store, including the parent, and from the two score words.

All input fields are public. The score words and flags accept all bit patterns.

### Returns

- `LANTERN_OK` writes 1 when the boost applies and 0 otherwise.
- `LANTERN_INVALID_VALIDATOR_INDEX` means a counted equivocator has no justified registry entry.
- `LANTERN_INVALID_OVERFLOW` means the accumulated score would exceed the u64 range.

### Function does

- Starts with the pending score and visits validators in index order. For each row with both `STORE_BOOST_COMMITTEE` and `STORE_EQUIVOCATING`, checks `STORE_IN_REGISTRY` and adds the effective balance. The first failed check determines the error.
- Applies the boost when the final score reaches the threshold.
- Below the threshold, suppresses the boost exactly when another block by the parent's proposer in the parent's slot met the payload committee deadline. Root identity follows from the unique live row for each root.

### Function never

- Changes the output on failure or writes outside it.
- Calls another function, makes an OS call or keeps a pointer after returning.

### Limits

- Executes at most `48 + 16 * validators + 18 * nodes` modeled instructions.
- Uses 8 bytes of stack on x86-64 for the return address and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_boost_applies`, local to the Gloas object.
- Uses the core ABI from section 6 with pointers in order `store`, `parent`, `scores`, `out`. Only the status is returned in a register.

### Reference

- The [cached reference](../../lean/Reference/LanternReference/BoostApplies.lean) uses ETHLIB checked addition. The [agreement theorem](../../lean/Reference/LanternReference/BoostApplies/Agreement.lean) proves the previous-slot branch of [ETHLIB shouldApplyProposerBoost](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/ForkChoice/Head.lean#L270) for a nonzero boost root. It allows a permutation of the committee contributions and covers total overflow. The caller supplies the checked fraction, vote score, complete block directory, representable slot successors, registry entries and committee cache. The helper also defines errors for malformed caches independently of this correspondence.
- The [vectors](../../tests/generator/boost_applies.py) cover mask combinations, threshold equality, timeliness, row identity, registry misses and overflow. The [Lean runner](../../tests/runner/lean/BoostAppliesVectors.lean) checks both presets. The [ABI runner](../../tests/runner/boost_applies.c) checks the linked decisions, preserved registers, stack use and write bounds at guard pages.

### Proofs

- The expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_boost_applies/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_boost_applies/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_boost_applies/Statement.lean) cover `equal`, entry witnesses and two-run data and control traces.
- The [linked checker](../../tests/runner/check_boost_applies_linked.py) binds each body and both caller sequences, including the saved parent, threshold and pending score, output address, status checks and success load. The callers' construction of the caches is a separate obligation.

## Function `lantern_boost_committee`

The members of the committees of one slot, for `STORE_BOOST_COMMITTEE`.

### Signature

```
lantern_boost_committee(store, state, slot, scratch) -> (status, members)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | [`Store`](#type-store) |
| `state` | input | `BeaconState` |
| `slot` | input | u64 in a register |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) of S(4) for the validators of `state` |

### Returns

- `LANTERN_OK`: the second value is the address of an `IndexList` of the members, the last list of `scratch`.
- A failure of get_committee_count_per_slot or get_beacon_committee.

### Caller must

- Keep the last list of `scratch` while the members are in use.
- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- Joins get_beacon_committee(state, slot, i) for each committee index i of the slot, with the store config's `CommitteeCache`; the committees of one slot are disjoint, so the list has room for every validator.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 128 bytes on x86-64 (return address included), 128 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_boost_committee`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns two values: x0, rax or a0, then x1, rdx or a1.
- Argument order: `store`, `state`, `slot`, `scratch`.

## Function `lantern_checkpoint_block`

Find the ancestor at the first slot of the requested epoch.

### Signature

```
lantern_checkpoint_block(store, node, epoch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | [Store](#type-store) |
| `node` | input | Two u64 words holding a live block index and pending payload status (2) |
| `epoch` | input | u64 |
| `out` | output | Two u64 words holding the ancestor index and payload status |

### Returns

- `LANTERN_OK` (0) with the checkpoint node in `out`.
- `LANTERN_INVALID_OVERFLOW` (4) when the first slot exceeds u64.
- `LANTERN_INVALID_UNKNOWN_BLOCK` (33) when the walk needs a missing parent. Both failures leave all output bytes unchanged.

### Caller must

- Supply borrowed readable inputs and an exclusive writable result disjoint from the inputs, code and constants. Align every argument to eight bytes. Keep all spans in the address space and outside the stack. Keep the inputs stable until return.
- Use the linked preset and fork. Supply a valid store whose header gives its byte extent, block table offset (2224) and live count. The table at the preset's stride must fit that extent.
- Supply a live index with pending status. Every parent index must be earlier than its child or the all-ones sentinel. On Gloas every present parent must have a valid payload code (0 through 2).
- Treat the store, node, epoch, arguments and stack geometry as public. Timing, accessed addresses and the returned status and node can reveal the traversal.

### Function does

- Check the epoch multiplication by 32 on mainnet or 8 on minimal. If it fits, call [`lantern_ancestor`](#function-lantern_ancestor) with a temporary slot word and the original output pointer.
- Return the first node at or before that slot. Its status is pending on an immediate hit or before Gloas. Otherwise it is the payload status from the last parent edge.

### Function never

- Mutates inputs, keeps pointers after return or makes an OS call.

### Limits

- Visits at most the live block count. The function uses 32 bytes of stack on each ISA including the return address on x86-64. The peak including the callee is 40 bytes on x86-64 and 32 on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_checkpoint_block`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `store`, `node`, `epoch`, `out`.

### Proofs

- [x86_64](../../lean/Proofs/LanternProofs/X86_64/lantern_checkpoint_block/Equal.lean) takes at most `36 + 8 * count` instructions including the walk.
- [arm64](../../lean/Proofs/LanternProofs/ARM64/lantern_checkpoint_block/Equal.lean) takes at most `32 + 8 * count` instructions including the walk.
- [riscv64](../../lean/Proofs/LanternProofs/RISCV64/lantern_checkpoint_block/Equal.lean) takes at most `40 + 7 * count` instructions including the walk.
- The [reference](../../lean/Reference/LanternReference/CheckpointBlock.lean) proves agreement with ETHLIB’s `Store.getCheckpointBlock` for represented stores. The machine proofs cover both preset shifts, all eight forks, the linked callee, status, memory effects, stack restoration and instruction addresses.

## Function `lantern_committee_fraction`

Calculate a percentage of the justified state's committee weight.

### Signature

```
lantern_committee_fraction(total, percent, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `total` | input | Pointer to the cached total balance in Gwei, little-endian u64 |
| `percent` | input | Pointer to a little-endian u64 percentage |
| `out` | output | Pointer to a writable little-endian u64 balance in Gwei |

### Returns

- `LANTERN_OK` (0) when the product fits in a u64.
- `LANTERN_INVALID_OVERFLOW` (4) when the product exceeds the u64 range.

### Caller must

- Supply three public, eight-byte aligned words in the address space. Both inputs must be readable. Reserve the output exclusively, separate from inputs, code, constants and callee stack. Use public invocation timing and results.
- For fork choice, pass the address of `Store_balances_total` at offset 256. The caller maintains its correspondence with ETHLIB's total balance of unslashed active validators in the justified state. The arithmetic accepts every u64 pair.

### Function does

- Divide the balance by the preset's slots per epoch, rounding down. Multiply by the percentage with checked u64 arithmetic, divide by 100 rounding down and write the result.
- Leave the output unchanged on overflow, even if dividing the full product by 100 would have produced a value within range.

### Function never

- Reads the previous output, writes outside the output word, retains pointers, calls another function or makes an OS call.

### Effects

- No external effects.

### Limits

- Stack of its own: 8 bytes on x86-64 including the return address, 0 bytes on ARM64 and RISC-V.
- At most 11 instructions on x86-64, 12 on ARM64 and 11 on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_committee_fraction`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes on ARM64 are x0 and x3 to x5, on x86-64 rax, rcx, rdx and r8, and on RISC-V a0 and a3 to a5.
- Argument order: `total`, `percent`, `out`.

### Reference

- The [reference and cache agreement theorem](../../lean/Reference/LanternReference/CommitteeFraction.lean) use ETHLIB [calculateCommitteeFraction](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/ForkChoice/Head.lean) and its checked u64 operations.
- The [vectors](../../tests/generator/committee_fraction.py) exercise both presets, rounding boundaries and overflow. [Lean](../../tests/runner/lean/CommitteeFractionVectors.lean) checks expected values and the [guarded runner](../../tests/runner/committee_fraction.c) tests linked code and write confinement.

### Proofs

- The expected `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_committee_fraction/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_committee_fraction/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_committee_fraction/Statement.lean) cover the result, frame, ABI, instruction bounds and public traces.
- The [linked checker](../../tests/runner/check_committee_fraction_linked.py) checks the fork-specific callers, argument offsets, status tests, success loads and resolved transfers. Cache construction remains a separate caller obligation.

## Function `lantern_filter_tree`

get_filtered_node_tree as one flag per node.

### Signature

```
lantern_filter_tree(store, scratch) -> (status, flags, justified)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | [`Store`](#type-store) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) of S(1) for the node count |

### Returns

- `LANTERN_OK`: the second value is the address of the flags at the end of `scratch`, the third the justified node.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.
- `LANTERN_INVALID_OVERFLOW` or `LANTERN_INVALID_UNKNOWN_BLOCK`: a spec computation failed.

### Caller must

- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Sets `F_VIABLE` in the flags of each node in the tree of get_filtered_node_tree.
- Leaves out an `INVALIDATED` node and its subtree.
- Gloas: sets `F_VIABLE` for the node's pending node, `F_VIABLE_E` and `F_VIABLE_F` for its empty and full nodes, and `F_FULLOK` when its full node exists; the leaf checks are lantern_viable_leaf. An `INVALIDATED` payload leaves out the block's full node and the nodes that build on it.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 192 bytes on x86-64 (return address included), 192 bytes on ARM64, 176 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_filter_tree`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns three values: x0, x1, x2 on ARM64; rax, rdx, rcx on x86-64; a0, a1, a2 on RISC-V.
- Argument order: `store`, `scratch`.

## Function `lantern_find_node`

Find the newest BlockNode with a given root.

### Signature

```
lantern_find_node(table, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | pointer to the BlockNode table |
| `query` | input | pointer to a 32-byte root followed by three little-endian u64 words (row count, backwards step and starting offset) |
| `out` | output | pointer to a little-endian u64 distance from the newest node |

### Returns

- Returns `LANTERN_OK` (0) whether the root was found or missing.

### Caller must

- Supply a readable table and query and a writable output word for the call.
  Establish the number of accessible rows and their byte stride independently.
  Encode the backwards step as the two’s complement of the stride. The starting offset
  is zero for an empty table and (count − 1) × stride otherwise.
  Keep the output separate from the code and the return address.
  Synchronize access through return. The roots and layout are public.

### Function does

- Compares the leading root of each row, from newest to oldest.
- Writes the number of newer nodes before the first match or `NODE_NONE` (2^64 − 1)
  for no match, including an empty table. The caller converts a match to a store index
  by subtracting this distance from count − 1.
- Returns OK.

### Function never

- Calls another function.
- Writes outside the output word.
- Makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- Each pointer is 8-byte aligned. The table has count rows of the indicated
  stride, a multiple of eight and at least 32 bytes for a nonempty table.
  BlockNode rows are 328 bytes for minimal and 576 bytes for mainnet.
  For n rows, the instruction bounds are 24*n + 10 on ARM64, 17*n + 8 on x86-64
  and 22*n + 9 on RISC-V.
  The ranges fit in the address space and the output overlaps neither input.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_find_node`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns the status in x0, rax or a0.
- Registers it changes on ARM64 are x0 and x9 to x12, on x86-64 rax, rdi, rcx and r8, and on RISC-V a0 and t0 to t3.
- Argument order: `table`, `query`, `out`.

### Reference

- [`FindNode.spec`](../../lean/Reference/LanternReference/FindNode.lean) searches the store in reverse insertion order.
  The proof relates four word comparisons to equality on [ETHLIB roots](../../lean/Reference/LanternReference/ConsensusEquality.lean).
  The table layout belongs to Lantern.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_find_node/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_find_node/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_find_node/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace depends on the public root and table. The caller establishes the memory and lifetime conditions. The loader preserves the linked instructions and ISA profile.
- The [linked checks](../../tests/runner/check_find_node_linked.py) cover each direct call and the three-pointer argument setup. [Vectors](../../tests/runner/find_node.c) exercise both preset strides, empty tables, missing and duplicate roots and differences at all 256 bit positions.

## Function `lantern_is_proposer_equivocation`

is_proposer_equivocation of the fork choice.

### Signature

```
lantern_is_proposer_equivocation(store, node) -> flag
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | [`Store`](fork-choice.md#type-store) |
| `node` | input | u64 in a register: the index of a node |

### Caller must

- Pass a valid, readable, 8-byte aligned, non-wrapping `Store` buffer `store` of at least `STORE_FIXED` (`2224`) bytes (`store % 8 == 0`, `Fits store 2224`), with 8-byte aligned `blocksPartOffset` (`store + 264`, `blocksPartOffset >= 2224`, `blocksPartOffset % 8 == 0`) and a valid, readable, non-wrapping `store.blocks` array at `store + blocksPartOffset` of `blocksCount * blockNodeSize(preset)` bytes (`576` bytes per `BlockNode` on mainnet, `328` on minimal).
- Pass `node < blocksCount`.
- Ensure `store.blocks` has pairwise distinct `BlockNode.root` values over `0 ..< blocksCount`.

### Function does

- Reads `blocksPartOffset` (`store + 264`), computes `target_node = store + blocksPartOffset + node * blockNodeSize(preset)`, reads `target_proposer = BlockNode.proposer_index` (`target_node + 72`) and `target_slot = BlockNode.slot` (`target_node + 64`), and reads `blocksCount` (`store + 272`) and `blocksPartOffset` (`store + 264`).
- Scans `i = 0 ..< blocksCount`: for each node at `store + blocksPartOffset + i * blockNodeSize(preset)`, reads `BlockNode.proposer_index` (`+72`), and if `proposer_index == target_proposer`, reads `BlockNode.slot` (`+64`) and increments `matches` when `slot == target_slot`.
- Returns `1` when `matches > 1` (more than one node has the proposer index and slot of `node`), else `0`.
- The spec scans `store.blocks`; lantern scans the nodes of the store.

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_is_proposer_equivocation`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `store`, `node`.

### Reference

- `lean/Reference/LanternReference/IsProposerEquivocation.lean`: `Lantern.Reference.IsProposerEquivocation.spec` backed by `ImportedEthLib` (`EthLib.Consensus.ForkChoice.ProposerHead.isProposerEquivocation` / `EthLib.Consensus.Store.isProposerEquivocation`) via `Lantern.Reference.IsProposerEquivocation.isProposerEquivocation_eq_expectedBool`, with `Lantern.Reference.IsProposerEquivocation.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_is_proposer_equivocation.Equal`): `Lantern.X86_64.lantern_is_proposer_equivocation.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 10 * blocksCount + 15`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_is_proposer_equivocation.Equal`): `Lantern.ARM64.lantern_is_proposer_equivocation.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 9 * blocksCount + 14`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_is_proposer_equivocation.Equal`): `Lantern.RISCV64.lantern_is_proposer_equivocation.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 9 * blocksCount + 15`, `stackBound = 0`).

## Function `lantern_is_valid_dependent_root`

is_valid_dependent_root of the gloas fork choice.

### Signature

```
lantern_is_valid_dependent_root(store, node, dependent_slot, head) -> flag
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | [`Store`](fork-choice.md#type-store) |
| `node` | input | u64 in a register: the index of the node of the root |
| `dependent_slot` | input | u64 in a register |
| `head` | input | u64 in a register: the index of the node of get_head(store) |

### Caller must

- Pass a valid, readable, 8-byte aligned, non-wrapping `Store` buffer `store` of at least `STORE_FIXED` (`2224`) bytes (`store % 8 == 0`, `Fits store 2224`), with 8-byte aligned `blocksPartOffset` (`store + 264`, `blocksPartOffset >= 2224`, `blocksPartOffset % 8 == 0`) and a valid, readable, non-wrapping `store.blocks` array at `store + blocksPartOffset` of `blocksCount * blockNodeSize(preset)` bytes (`576` bytes per `BlockNode` on mainnet, `328` on minimal).
- Pass `node < blocksCount`, `head < blocksCount`, and `dependent_slot < 2^64`.
- Ensure `store.blocks` has pairwise distinct `BlockNode.root` values over `0 ..< blocksCount`, and consistent `BlockNode.parent` indices (`node_i.parent == node ↔ node_i.parent_root == store.blocks[node].root`).

### Function does

- If `node == head`, returns `1` immediately.
- Otherwise reads `blocksCount` (`store + 272`) and `blocksPartOffset` (`store + 264`) and scans `i = 0 ..< blocksCount`: for each node at `store + blocksPartOffset + i * blockNodeSize(preset)`, reads `BlockNode.parent` (`+80`), and if `parent == node`, reads `BlockNode.slot` (`+64`); returns `1` on the first child with `slot > dependent_slot`, or `0` after scanning all nodes.
- The spec scans `store.blocks`; lantern scans the nodes of the store.

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_is_valid_dependent_root`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `store`, `node`, `dependent_slot`, `head`.

### Reference

- `lean/Reference/LanternReference/IsValidDependentRoot.lean`: `Lantern.Reference.IsValidDependentRoot.spec` backed by `ImportedEthLib` (`EthLib.Consensus.Store.isValidDependentRoot`, `EthLib.Consensus.Store.getHead`) via `Lantern.Reference.IsValidDependentRoot.isValidDependentRoot_eq_expectedBool`, with `Lantern.Reference.IsValidDependentRoot.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_is_valid_dependent_root.Equal`): `Lantern.X86_64.lantern_is_valid_dependent_root.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 9 * blocksCount + 9`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_is_valid_dependent_root.Equal`): `Lantern.ARM64.lantern_is_valid_dependent_root.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 10 * blocksCount + 8`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_is_valid_dependent_root.Equal`): `Lantern.RISCV64.lantern_is_valid_dependent_root.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 9 * blocksCount + 8`, `stackBound = 0`).

## Function `lantern_head`

get_head of the store, with the weights of lantern_weights.

### Signature

```
lantern_head(store, scratch) -> (status, head, payload_status)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | [`Store`](#type-store) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) of S(2) for the node count; gloas: S(4) |

### Returns

- `LANTERN_OK`: the second value is the head node; gloas: the third is its payload status.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.
- `LANTERN_INVALID_OVERFLOW` if a weight or a checked successor overflows.
- `LANTERN_INVALID_UNKNOWN_BLOCK` if a required block lookup fails.

### Caller must

- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Walks from the justified node to the child of most weight, ties broken by the larger root, as get_head does.
- Gloas walks the pending, empty and full nodes as lantern_get_head describes. For a full previous-slot candidate it supplies the [extension query](#function-lantern_should_extend_payload). It checks both affirmative votes for a verified payload and looks up a nonzero boost root only if those votes do not both pass. An unknown block at this lookup propagates as `LANTERN_INVALID_UNKNOWN_BLOCK`. The tiebreaker is twice the answer.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V; Gloas uses 384 bytes on each including 256 bytes for vote, boost lookup and decision storage.

### ABI

- Role: L0.
- Symbol: `lantern_head`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns two values: x0, rax or a0, then x1, rdx or a1; gloas returns a third: x2, rcx or a2.
- Argument order: `store`, `scratch`.

## Function `lantern_notify_ptc_messages`

notify_ptc_messages of a block body: the checks of its on_payload_attestation_message calls, or their votes.

### Signature

```
lantern_notify_ptc_messages(store, state, body, write) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | state | [`Store`](#type-store) |
| `state` | input | `BeaconState`: the block's post-state |
| `body` | input | `BeaconBlockBody` |
| `write` | input | u64 in a register: 0 to check, 1 to record |

### Returns

- `LANTERN_OK`: with `write` 0, every check holds; with `write` 1, the votes are recorded.
- `LANTERN_INVALID_UNKNOWN_BLOCK`, or a failure of get_ptc: the first check that fails.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- Returns at once when `state.slot` is 0, as the spec does.
- For each payload attestation with an attesting index: its block must be in the store; a `data.slot` other than the block's slot records nothing, as the spec's early return does; else each set bit k gives the vote of validator ptc[k] to each of its positions (lantern_ptc_vote).
- lantern_on_block calls it with 0 before any change and with 1 among its writes.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 224 bytes on x86-64 (return address included), 224 bytes on ARM64, 224 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_notify_ptc_messages`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `store`, `state`, `body`, `write`.

## Function `lantern_on_tick_per_slot`

on_tick_per_slot of the spec.

### Signature

```
lantern_on_tick_per_slot(store, time_ms)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | state | [`Store`](#type-store) |
| `time_ms` | input | u64 in a register: the time in milliseconds |

### Caller must

- `time_ms` is not before the store's `genesis_time_ms`.

### Function does

- Sets the store's time, resets the proposer boost at a new slot, and at a new epoch's first slot updates the checkpoints from the unrealized ones, as on_tick_per_slot does.
- Makes every check before it changes `store`, so a call that fails a spec check leaves `store` unchanged ("Invalid calls to handlers must not modify store").

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_on_tick_per_slot`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `store`, `time_ms`.

### Reference

- `lean/Reference/LanternReference/OnTickPerSlot.lean`: `Lantern.Reference.OnTickPerSlot.spec` backed by `EthLib.Consensus.ForkChoice.Handlers.onTickPerSlot` across both presets (`mainnet` and `minimal`) and tail-calling verified `lantern_update_checkpoints`.

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_on_tick_per_slot.Equal`): `Lantern.X86_64.lantern_on_tick_per_slot.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 43`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_on_tick_per_slot.Equal`): `Lantern.ARM64.lantern_on_tick_per_slot.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 45`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_on_tick_per_slot.Equal`): `Lantern.RISCV64.lantern_on_tick_per_slot.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 52`, `stackBound = 0`).

## Function `lantern_payload_vote`

payload_timeliness or payload_data_availability of a block node: more than half of the PTC voted the value.

### Signature

```
lantern_payload_vote(query, answer) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `query` | input | 23 little-endian u64 words, described below |
| `answer` | output | u64, 0 or 1 |

### Returns

- `LANTERN_OK` on every valid call.

### Caller must

- Supply disjoint, 8-byte aligned buffers of 184 readable and 8 writable bytes.
- Set the first four words to the alternating masks for groups of 1, 2, 4 and 8 bits, respectively `0x5555555555555555`, `0x3333333333333333`, `0x0f0f0f0f0f0f0f0f` and `0x00ff00ff00ff00ff`.
- Set word 4 (counting from zero) to zero to ask for the affirmative side, or all ones for the negative side. Set word 5 to the node's verification flag (0 or 1) and word 6 to half the preset PTC size.
- Starting at word 7, supply eight pairs of presence and value bitmaps of the selected vote, either timeliness or data availability. Each pair covers 64 consecutive committee positions, least significant bit first. Clear presence bits beyond the preset PTC size.

### Function does

- Writes 1 if strictly more than half the committee voted for the requested side, else 0. A missing vote counts for neither side.
- An unverified payload counts as late and unavailable regardless of the votes. In this case writes 1 only for the negative side.

### Function never

- Calls another function.
- Writes outside `answer`.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_payload_vote`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `query`, `answer`.

## Function `lantern_ptc_vote`

Count the positions of a validator in a Gloas payload timeliness committee and optionally record the vote at every matching position.

### Signature

```
lantern_ptc_vote(node, ptc, vote, count) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `node` | state | One [BlockNode](#type-blocknode), 328 bytes on minimal or 576 on mainnet |
| `ptc` | input | The slot committee, PTC_SIZE consecutive u64 validator indices |
| `vote` | input | Four u64 words in order, validator index, payload present, blob data available and record |
| `count` | output | One u64 match count |

### Returns

- `LANTERN_OK` (0) after writing the count, including zero for a nonmember.

### Caller must

- Pass borrowed, eight-byte aligned pointers. Keep both inputs stable and readable. Give the function exclusive read and write access to the node and count, disjoint from each other, the inputs, code, constants and stack. All spans must fit the address space and use canonical addresses on x86-64.
- Supply 16 committee entries on minimal or 512 on mainnet. Encode the last three vote words as zero or one.
- Treat all arguments, data, stack geometry and results as public. Branches and addresses can reveal the matching positions and vote flags.

### Function does

- Inspect every committee position, counting repeated indices separately even when recording is disabled.
- When recording is enabled, set the timeliness and availability presence bits at each matching position. Replace the corresponding values with the two vote flags. The four consecutive bitfields begin at byte 288 and each occupies PTC_SIZE / 8 bytes, in timeliness set, timeliness value, availability set and availability value order.

### Function never

- Changes any other node bits, mutates inputs, keeps pointers after return, invokes a callee or makes an OS call.

### Limits

- The scan takes PTC_SIZE iterations. Stack use is eight bytes on x86-64 including the return address and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_ptc_vote`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `node`, `ptc`, `vote`, `count`.

### Proofs

- [x86_64](../../lean/Proofs/LanternProofs/X86_64/lantern_ptc_vote/Equal.lean) takes at most `12 + 19 * PTC_SIZE` instructions.
- [arm64](../../lean/Proofs/LanternProofs/ARM64/lantern_ptc_vote/Equal.lean) takes at most `12 + 32 * PTC_SIZE` instructions.
- [riscv64](../../lean/Proofs/LanternProofs/RISCV64/lantern_ptc_vote/Equal.lean) takes at most `13 + 34 * PTC_SIZE` instructions.
- The [reference](../../lean/Reference/LanternReference/PtcVote.lean) uses pinned ETHLIB `ptcPositions` and `setPtcVotes` for both presets and specifies each physical bit, including values under unset presence bits.

## Function `lantern_should_build_on_full`

Gloas proposer decision for a resolved, nonpending head. The [EthLib operation](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/ForkChoice/PayloadVotes.lean) is `Store.shouldBuildOnFull`.

### Signature

```
lantern_should_build_on_full(query, answer) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `query` | input | Five little-endian u64 words in order, head block slot, requested slot, payload status, late vote result and missing data vote result |
| `answer` | output | u64 flag |

### Caller must

- Supply a stable 40-byte query and an exclusive disjoint writable eight-byte answer. Align both to eight bytes and keep both extents in address space. The initial answer bytes are arbitrary.
- Resolve the head block in the store. Pass its slot and status, empty (0) or full (1). Both slot words accept the entire u64 range.
- Pass Boolean vote results as 0 or 1. For a full head at the previous slot, use [payload vote](#function-lantern_payload_vote) for negative timeliness and, unless already late, negative data availability. Ignored flags can take either value.
- Establish the core entry, return, stack and image conditions. All query fields and addresses are public.

### Returns

- `LANTERN_INVALID_OVERFLOW` if the head slot is the maximum u64. The answer stays unchanged.
- `LANTERN_OK` otherwise.

### Function does

- Checks the successor of the block slot. Writes 1 for a full head unless the successor is the requested slot and either vote rejects the payload. Writes 0 for all other successful cases.

### Function never

- Reads the old answer, modifies the query or writes outside the answer.
- Calls another function or the OS, or retains a pointer.

### Limits

The stack bound is eight bytes on x86-64 including the return address and zero on ARM64 and RISC-V.

### ABI

The local L0 symbol `lantern_should_build_on_full` uses the core pointer arguments `query`, `answer` in that order and returns a status.

### Reference

The [reference and agreement theorem](../../lean/Reference/LanternReference/ShouldBuildOnFull.lean) use EthLib's checked addition. For a known head and a nonpending status, `agrees` proves equivalence to `Store.shouldBuildOnFull` given the requested vote results. It needs no vote lookup for a different slot or an empty head, and no data availability lookup after a late vote.

### Proofs

- The `equal` proofs cover the status, the answer, preservation on failure, the core ABI, effects, accesses and a bound of 16 modeled instructions. The registered statements include non-vacuity and the public memory and control traces for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_should_build_on_full/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_should_build_on_full/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_should_build_on_full/Statement.lean).
- The [linked checker](../../tests/runner/check_should_build_on_full_linked.py) binds the full body and the query and answer addresses, call destination, status branch and answer load in node proposal and bid compatibility. The [vote checker](../../tests/runner/check_payload_vote_linked.py) binds both negative committee calls in each caller and the two affirmative calls for payload extension. The loader must preserve those transfers and code bytes.
- Caller proofs remain separate. Each caller resolves the correct block, supplies the public query and establishes the entry conditions. The RISC-V model requires code and data in scalar Sail RAM. The ABI harness supplements modeled state with x87 control word and ARM64 FPCR checks. The traces make no physical timing claim.

### Test vectors

The [generator](../../tests/generator/should_build_on_full.py) exercises all eight flag combinations for 50 slot pairs, including maximum and wrapped values. The [Lean runner](../../tests/runner/lean/ShouldBuildOnFullVectors.lean) checks the 400 outcomes. The [ABI harness](../../tests/runner/should_build_on_full.c) runs the linked body with guarded input and output pages at three placements, checking preservation on overflow.

### Performance

The interface revision adds a fixed query and answer to caller stack storage. The following measurements include query preparation and the changed status handling in `lantern_gloas_node_build_on_full`. The previous flag-returning interface was faster on this workload. Results are median nanoseconds per call with observed ranges from 12 warmed pairs in alternating order on Linux x86-64, core 12, using the mainnet scalar build and 100,000 calls per sample. The head slot was 32. The next slot was 33 except for the first row, which used 34.

| Case | Previous interface | Pointer and status interface |
|---|---|---|
| Full, different slot | 2.103 (2.098–2.231) | 2.485 (2.483–2.539) |
| Empty | 2.293 (2.291–2.299) | 2.682 (2.674–2.794) |
| Full, unverified payload | 11.622 (11.528–11.682) | 13.947 (13.566–14.198) |
| Full, all late | 11.681 (11.486–11.733) | 13.939 (13.842–14.233) |
| Full, all data missing | 21.810 (21.678–21.988) | 24.677 (24.311–24.876) |
| Full, no votes | 21.713 (21.461–21.963) | 24.558 (24.244–24.763) |

## Function `lantern_should_extend_payload`

Gloas extension decision for a resolved node in the previous slot. The [EthLib operation](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/ForkChoice/PayloadVotes.lean) is `Store.shouldExtendPayload`.

### Signature

```
lantern_should_extend_payload(query, answer) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `query` | input | Five little-endian u64 words in order, verified, timely, available, boosted child and full parent |
| `answer` | output | u64 flag |

### Caller must

- Supply a stable 40-byte query and an exclusive disjoint writable eight-byte answer. Align both to eight bytes and keep both extents in address space. The initial answer bytes are arbitrary.
- Supply Boolean words encoded as 0 or 1. Resolve the block and check that its slot plus one is the current slot. Pass whether its payload is verified.
- For a verified payload, supply both affirmative [payload vote](#function-lantern_payload_vote) results. Unless both pass, resolve any nonzero proposer boost root. Set boosted child if there is a boosted block whose parent root is the query root. In that case pass whether its parent node is full. Ignored flags can take either value.
- Handle store lookup and slot errors before the call. In particular, [head](#function-lantern_head) reports an unknown boosted block only when its lookup is needed.
- Establish the core entry, return, stack and image conditions. All query fields and addresses are public.

### Returns

- `LANTERN_OK`.

### Function does

- Writes 1 exactly when the payload is verified and at least one of the following holds. Both votes pass, no boosted block builds on this block, or the boosted child builds on its full node. Otherwise writes 0.

### Function never

- Reads the old answer, modifies the query or writes outside the answer.
- Calls another function or the OS, or retains a pointer.

### Limits

The stack bound is eight bytes on x86-64 including the return address and zero on ARM64 and RISC-V.

### ABI

The local L0 symbol `lantern_should_extend_payload` uses the core pointer arguments `query`, `answer` in that order and returns a status.

### Reference

The [reference and agreement theorem](../../lean/Reference/LanternReference/ShouldExtendPayload.lean) cover Gloas before the Heze inclusion-list check. For a known previous-slot block, `agrees` proves equivalence to EthLib's `Store.shouldExtendPayload` from the verified flag, the vote lookups and the required proposer boost facts. The caller establishes those facts and handles lookup errors.

### Proofs

- The `equal` proofs cover the status and answer, the core ABI, effects, memory accesses and a bound of 10 modeled instructions on x86-64 or 13 on ARM64 and RISC-V. The statements include non-vacuity and public memory and control traces for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_should_extend_payload/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_should_extend_payload/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_should_extend_payload/Statement.lean).
- The [linked checker](../../tests/runner/check_should_extend_payload_linked.py) binds the body, argument addresses, transfer, status check and result load in the Gloas head walk. The [vote](../../tests/runner/check_payload_vote_linked.py) and [block lookup](../../tests/runner/check_find_node_linked.py) checks cover the calls that now supply the query. The caller's semantic proof is separate.
- The loader preserves the checked code and placements. The scalar Sail execution uses its modeled RAM window. The harness checks x87 control and ARM64 FPCR outside the modeled state. The traces make no physical timing claim.

### Test vectors

The [generator](../../tests/generator/should_extend_payload.py) enumerates all 32 flag combinations, including ignored values. The [Lean runner](../../tests/runner/lean/ShouldExtendPayloadVectors.lean) checks the outcomes. The [ABI harness](../../tests/runner/should_extend_payload.c) places both arguments at both page edges and at interior offsets and checks the entire output page.

### Performance

The interface revision moves the vote and boost queries into the Gloas head walk. The head frame grows from 128 to 384 bytes on each ISA and the decision no longer allocates a 288-byte frame. The table reports median nanoseconds per head walk and observed ranges for 12 warmed pairs with alternating order, 100,000 calls per sample on Linux x86-64 core 12. The mainnet scalar fixture uses one previous-slot node and no validators. Synthetic boost and parent fields exercise the listed comparisons and error path. Both linked versions returned the same status, node and payload status on success and the same error on the failed lookup.

| Case | Previous interface | Pointer and status interface |
|---|---|---|
| Unverified, no full candidate | 12.764 (12.250–12.906) | 12.780 (12.550–42.212) |
| No votes or boost | 36.875 (36.657–38.022) | 37.437 (37.137–38.802) |
| Both votes pass, unknown boost | 39.688 (39.622–39.796) | 40.076 (39.947–40.182) |
| Boost with a different parent | 42.953 (42.570–43.283) | 41.670 (41.297–41.877) |
| Boost with empty parent | 42.706 (42.486–42.873) | 42.982 (42.746–43.183) |
| Boost with full parent | 43.178 (42.692–43.377) | 42.389 (41.998–42.837) |
| Missing required boost | 41.880 (41.502–42.111) | 40.025 (39.586–40.248) |

## Function `lantern_u256_lo`

Whether one Uint256 is below another.

### Signature

```
lantern_u256_lo(a, b) -> flag
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `a` | input | Uint256: 32 bytes, little endian |
| `b` | input | Uint256: 32 bytes, little endian |

### Caller must

- Pass 8-byte aligned pointers `a` and `b`, each backed by 32 readable bytes.

### Function does

- Reads 32 little-endian bytes at `a` and 32 little-endian bytes at `b` as `EthLib.Base.U256` values (`EthLib.Base.ByteOrder.ofLE`) and returns 1 when `a` is below `b`, else 0.

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_u256_lo`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes, on ARM64: x0, x2 to x4.
- Argument order: `a`, `b`.

### Reference

- `lean/Reference/LanternReference/U256Lo.lean`: `Lantern.Reference.U256Lo.spec` backed by `ImportedEthLib` (`EthLib.Base.U256`, `EthLib.Base.ByteOrder.ofLE`), with `Lantern.Reference.U256Lo.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_u256_lo.Equal`): `Lantern.X86_64.lantern_u256_lo.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 27`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_u256_lo.Equal`): `Lantern.ARM64.lantern_u256_lo.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 31`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_u256_lo.Equal`): `Lantern.RISCV64.lantern_u256_lo.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 35`, `stackBound = 0`).

## Function `lantern_update_checkpoints`

update_checkpoints of the spec.

### Signature

```
lantern_update_checkpoints(store, justified, finalized)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | state | [`Store`](#type-store) |
| `justified` | input | `Checkpoint` |
| `finalized` | input | `Checkpoint` |

### Caller must

- Pass 8-byte aligned, non-wrapping pointers `store` (2224-byte `STORE_FIXED` buffer), `justified` (40-byte `Checkpoint` buffer), and `finalized` (40-byte `Checkpoint` buffer), with `store + 24 .. store + 104` readable and writable and `justified` and `finalized` readable and disjoint from `store + 24 .. store + 104`.

### Function does

- Updates `store.justified_checkpoint` to `justified` when `store.justified_checkpoint.epoch < justified.epoch` and updates `store.finalized_checkpoint` to `finalized` when `store.finalized_checkpoint.epoch < finalized.epoch`, matching `EthLib.Consensus.Store.updateCheckpoints` / `EthLib.Consensus.ForkChoice.Handlers.updateCheckpoints`.
- Leaves all memory outside `store.justified_checkpoint` and `store.finalized_checkpoint` unchanged.

### Function never

- Calls another function.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_update_checkpoints`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Registers it changes, on ARM64: x3, x16, x17.
- Argument order: `store`, `justified`, `finalized`.

### Reference

- `lean/Reference/LanternReference/UpdateCheckpoints.lean`: `Lantern.Reference.UpdateCheckpoints.spec` backed by `EthLib.Consensus.ForkChoice.Handlers.updateCheckpoints` / `EthLib.Consensus.Store.updateCheckpoints`.

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_update_checkpoints.Equal`): `Lantern.X86_64.lantern_update_checkpoints.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 21`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_update_checkpoints.Equal`): `Lantern.ARM64.lantern_update_checkpoints.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 23`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_update_checkpoints.Equal`): `Lantern.RISCV64.lantern_update_checkpoints.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 29`, `stackBound = 0`).

## Function `lantern_update_unrealized_checkpoints`

update_unrealized_checkpoints of the spec.

### Signature

```
lantern_update_unrealized_checkpoints(store, justified, finalized)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | state | [`Store`](#type-store) |
| `justified` | input | `Checkpoint` |
| `finalized` | input | `Checkpoint` |

### Caller must

- Pass an 8-byte aligned, non-wrapping `Store` buffer at `store` (`STORE_FIXED = 2224` bytes, writable on `unrealized_justified_checkpoint` and `unrealized_finalized_checkpoint` at offsets `+104..+184`).
- Pass 8-byte aligned, non-wrapping 40-byte readable `Checkpoint` buffers at `justified` and `finalized`.
- Ensure `store` (`STORE_FIXED = 2224` bytes) is byte-disjoint from both `justified` (`40` bytes) and `finalized` (`40` bytes).

### Function does

- Compares `justified.epoch` against `store.unrealized_justified_checkpoint.epoch` and, if higher, copies the 40-byte `justified` checkpoint into `store + 104`, then compares `finalized.epoch` against `store.unrealized_finalized_checkpoint.epoch` and, if higher, copies the 40-byte `finalized` checkpoint into `store + 144`, matching `EthLib.Consensus.Store.updateUnrealizedCheckpoints`.
- Leaves every byte outside `store + 104 .. store + 184` unchanged.

### Function never

- Calls another function.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_update_unrealized_checkpoints`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Registers it changes, on ARM64: x3, x16, x17.
- Argument order: `store`, `justified`, `finalized`.

### Reference

- `lean/Reference/LanternReference/UpdateUnrealizedCheckpoints.lean`: `Lantern.Reference.UpdateUnrealizedCheckpoints.spec` backed by `ImportedEthLib` (`EthLib.Consensus.Store.updateUnrealizedCheckpoints`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_update_unrealized_checkpoints.Equal`): `Lantern.X86_64.lantern_update_unrealized_checkpoints.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 21`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_update_unrealized_checkpoints.Equal`): `Lantern.ARM64.lantern_update_unrealized_checkpoints.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 23`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_update_unrealized_checkpoints.Equal`): `Lantern.RISCV64.lantern_update_unrealized_checkpoints.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 29`, `stackBound = 0`).

## Function `lantern_validate_attestation`

validate_on_attestation, with the node of the head vote.

### Signature

```
lantern_validate_attestation(store, data, is_from_block) -> (status, head)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | [`Store`](#type-store) |
| `data` | input | `AttestationData` |
| `is_from_block` | input | u64 in a register: 1 or 0 |

### Returns

- `LANTERN_OK`: the attestation passes; the second value is the node of its head vote.
- `LANTERN_INVALID_ATTESTATION_TARGET`, `LANTERN_INVALID_ATTESTATION_SLOT`, `LANTERN_INVALID_FUTURE_SLOT`, `LANTERN_INVALID_UNKNOWN_BLOCK`, `LANTERN_INVALID_OVERFLOW`, or in gloas `LANTERN_INVALID_ATTESTATION` (the `index` checks): a check of validate_on_attestation fails.

### Function does

- Makes the checks of validate_on_attestation, in its order.

### Function never

- Writes memory but its own stack.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 160 bytes on ARM64, 160 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_validate_attestation`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns two values: x0, rax or a0, then x1, rdx or a1.
- Argument order: `store`, `data`, `is_from_block`.

## Function `lantern_viable_leaf`

The leaf check of filter_node_tree: correct_justified and correct_finalized of a node.

### Signature

```
lantern_viable_leaf(store, node, epoch, answer) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | [`Store`](#type-store) |
| `node` | input | pointer to the u64 index of a live node |
| `epoch` | input | pointer to the u64 current store epoch |
| `answer` | output | pointer to a u64 boolean |

### Caller must

- Pass aligned, non-wrapping ranges on a Gloas build. Each pointer has 8-byte alignment. The store and the two input words are readable and may overlap. The writable 8-byte answer is disjoint from all three.
- Supply the store extent at byte 0, the block table offset of 2224 at byte 264 and the live count at byte 272. The table must fit in the extent. Rows occupy 576 bytes on mainnet and 328 on minimal. A parent at row offset 80 is the all-ones sentinel or an earlier index.
- For ETHLIB agreement, the store must represent the finalized tree, the realized and unrealized justified epochs must match the corresponding ETHLIB entries, and the supplied epoch must equal the current store epoch. The machine and frame guarantees hold for every valid entry.

### Returns

- `LANTERN_OK`: writes 1 to `answer` when both checks hold and 0 otherwise.
- `LANTERN_INVALID_OVERFLOW` or `LANTERN_INVALID_UNKNOWN_BLOCK`: leaves the output unchanged on arithmetic overflow or a missing checkpoint block. The checked addition runs only when the justified epoch is nonzero and differs from the voting source. Its error takes precedence over a checkpoint lookup failure.

### Function does

- get_voting_source: the unrealized justified checkpoint when the current epoch is after the block's epoch, else the realized one.
- correct_justified: the store's justified epoch is GENESIS_EPOCH, or the source's epoch equals it, or the source's epoch + 2 is at least the current epoch.
- correct_finalized: the store's finalized epoch is GENESIS_EPOCH, or the finalized checkpoint block of the node is the store's finalized root.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 including the return address, zero on ARM64 and RISC-V.
- For `n` live rows the bounds are `7*n+50` instructions on x86-64, `8*n+55` on ARM64 and `7*n+53` on RISC-V. The trace depends only on public inputs. There are no callees.

### ABI

- Role: L0.
- Symbol: `lantern_viable_leaf`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Returns the status in rax, x0 or a0.
- Argument order: `store`, `node`, `epoch`, `answer`.

### Proofs

- [ViableLeaf.agrees](../../lean/Reference/LanternReference/ViableLeaf.lean) relates the store layout and current epoch to ETHLIB’s `Store.isViableLeaf`. The [vectors](../../tests/generator/viable_leaf.py) cover both presets, voting source selection, overflow and missing ancestors.
- Registered statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_viable_leaf/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_viable_leaf/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_viable_leaf/Statement.lean) cover the result, frame, ABI, step bound and public traces. The [linked checker](../../tests/runner/check_viable_leaf_linked.py) binds the leaf and both calls from `lantern_filter_tree`.
- The environment supplies mapped memory. The RISC-V model uses scalar Sail RAM. The x86-64 and ARM64 models omit the x87 control word and FPCR respectively.

## Function `lantern_weight`

get_weight of a node, with the store's balances.

### Signature

```
lantern_weight(store, node, payload_status) -> (status, weight)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | [`Store`](#type-store) |
| `node` | input | u64 in a register: the index of a ForkChoiceNode |
| `payload_status` | input | u64 in a register: gloas only, the node's payload status |

### Returns

- `LANTERN_OK`: the second value is the weight.
- `LANTERN_INVALID_OVERFLOW`: a sum leaves the u64 range.
- `LANTERN_INVALID_UNKNOWN_BLOCK`: a block on the way is not in the store.

### Function does

- Builds a stack query for the node and, when needed on Gloas, its pending boost parent. Passes a separate score slot to `lantern_attestation_score` and consumes it only on success.
- Passes the cached total and the applicable configuration percentage by address to `lantern_committee_fraction`. Reads the stack result only on success.
- On Gloas with a parent from the preceding slot, preserves the parent address and pending score across the threshold calculation. Passes the threshold and score together to `lantern_boost_applies`, propagates errors and reads the decision only on success.
- Adds the proposer score when the proposer boost root is the node or a descendant of it, as get_weight does.
- Gloas: get_weight of (node, payload_status), as lantern_get_weight describes; should_apply_proposer_boost is lantern_boost_applies.

### Function never

- Writes memory but its own stack.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 160 bytes on ARM64, 160 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_weight`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns two values: x0, rax or a0, then x1, rdx or a1.
- Argument order: `store`, `node`, `payload_status`.

## Function `lantern_weights`

get_weight of every node at once.

### Signature

```
lantern_weights(store, weights, flags) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | [`Store`](#type-store) |
| `weights` | output | u64 for each node; gloas: 24 bytes for each node, the weights of its pending, empty and full nodes |
| `flags` | state | u64 for each node |

### Returns

- `LANTERN_OK`: each node's weight is in `weights`.
- `LANTERN_INVALID_UNKNOWN_BLOCK`, or a failure of get_proposer_score: the proposer boost could not be added.

### Function does

- Passes the cached total and the applicable configuration percentage by address to `lantern_committee_fraction`. Reads the stack result only on success.
- On Gloas with a parent from the preceding slot, preserves the parent address and pending score across the threshold calculation. Passes the threshold and score together to `lantern_boost_applies`, propagates errors and reads the decision only on success.
- Each weight is get_weight of its node.
- A sum past 2^64 - 1 sets `F_OVERFLOW` in the flags of the node and of each node above it.
- Gloas: the weights are get_weight before is_previous_slot_payload_decision, which lantern_head applies; an overflow of the empty or full node's weight sets `F_OVERFLOW_E` or `F_OVERFLOW_F`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 192 bytes on x86-64 (return address included), 192 bytes on ARM64, 176 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_weights`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `store`, `weights`, `flags`.

## Type `Store`

The fork choice store: a value with two parts.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the buffer |
| 8 | `time_ms` | u64 | The spec's `store.time`, in milliseconds |
| 16 | `genesis_time_ms` | u64 | The spec's `store.genesis_time`, in milliseconds |
| 24 | `justified_checkpoint` | Checkpoint | The spec's `store.justified_checkpoint` |
| 64 | `finalized_checkpoint` | Checkpoint | The spec's `store.finalized_checkpoint` |
| 104 | `unrealized_justified_checkpoint` | Checkpoint | The spec's `store.unrealized_justified_checkpoint` |
| 144 | `unrealized_finalized_checkpoint` | Checkpoint | The spec's `store.unrealized_finalized_checkpoint` |
| 184 | `proposer_boost_root` | Root | The spec's `store.proposer_boost_root` |
| 216 | `balances_checkpoint` | Checkpoint | The checkpoint whose state gave the balances |
| 256 | `balances_total` | u64 | get_total_balance of the active unslashed validators of that state |
| 264 | `blocks` | PartRef | `BlockNode` entries, in the order they were added |
| 280 | `validators` | PartRef | `StoreValidator` entries, entry i for validator i |
| 296 | `config` | `Config` | The config the store was made with (lantern_get_forkchoice_store) |

### Rules

- `STORE_FIXED` (296 + `CONFIG_SIZE`) bytes of fixed fields; the `blocks` part starts there, the `validators` part after it.
- A parent node has a lower index than its children.
- The capacity of `blocks` is its part's bytes over `BlockNode__mem`; the `count` of `validators` is its capacity.
- `equivocating_indices`, `latest_messages`, `block_timeliness` and `unrealized_justifications` are fields of the entries.
- `store.blocks` of the spec is the `blocks` part.
- The caller keeps `store.block_states` and `store.checkpoint_states`, and passes the state a function reads as an argument.
- The store keeps the fields of those states that fork choice reads again later: the post-state `current_justified_checkpoint` of each block, and the balances of the justified checkpoint state.
- `store.checkpoint_states[store.justified_checkpoint]` is read through the balances: `balances_checkpoint`, `balances_total` and the `effective_balance` and `flags` of the validator entries.

## Type `ForkChoiceNode`

A node of the spec's fork choice. Before gloas: a u64, the index of its `BlockNode` in the store's `blocks`. Gloas: 16 bytes, the index and a payload status.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `index` | u64 | The index of the node's `BlockNode` in the store's `blocks` |
| 8 | `payload_status` | u64 | Gloas only: `PAYLOAD_STATUS_EMPTY`, `PAYLOAD_STATUS_FULL` or `PAYLOAD_STATUS_PENDING` |

### Rules

- The spec's nodes are always blocks of `store.blocks`, and a root names one node, so the index stands for the root.
- `NODE_NONE` names no node.
- Gloas: the spec's `ForkChoiceNode(root, payload_status)` is the index of the root and the status.

## Type `BlockNode`

The fields of a block that fork choice reads.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `root` | Root | hash_tree_root of the block |
| 32 | `parent_root` | Root | The block's `parent_root` |
| 64 | `slot` | u64 | The block's slot |
| 72 | `proposer_index` | u64 | The block's proposer |
| 80 | `parent` | u64 | Index of the parent node, or `NODE_NONE` |
| 88 | `justified_checkpoint` | Checkpoint | `current_justified_checkpoint` of the block's post-state |
| 128 | `unrealized_justified_checkpoint` | Checkpoint | `unrealized_justifications[root]` |
| 168 | `timely` | u64 | `block_timeliness[root]`: 1 or 0; 0 for the anchor |
| 176 | `block_hash` | Hash32 | `body.execution_payload.block_hash` of the block; of the anchor, its state's `latest_execution_payload_header.block_hash` |
| 208 | `payload_status` | u64 | `PAYLOAD_STATUS_*`: the execution engine's answer for the payload; `VALID` for the anchor |
| 216 | `finalized_epoch` | u64 | `finalized_checkpoint.epoch` of the block's post-state |
| 224 | `parent_block_hash` | Hash32 | `body.execution_payload.parent_hash`; gloas: the bid's `parent_block_hash`; a zero hash before bellatrix and for an anchor before gloas |
| 256 | `parent_payload` | u64 | get_parent_payload_status of the block: `PAYLOAD_STATUS_EMPTY` or `PAYLOAD_STATUS_FULL`; `FULL` before gloas and for the anchor |
| 264 | `payload_parent` | u64 | The node whose payload the block's payload builds on, or `NODE_NONE` |
| 272 | `payload_verified` | u64 | 1: is_payload_verified; 1 before gloas, 0 for a gloas anchor |
| 280 | `gas_limit` | u64 | Gloas: the bid's `gas_limit`, also for the anchor; 0 before gloas |
| 288 | `timeliness_set` | PTC_SIZE bits | `payload_timeliness_vote[root]`: bit k set when position k holds a vote |
| 288 + PTC_SIZE / 8 | `timeliness_value` | PTC_SIZE bits | Bit k: the vote of position k, when it has one |
| 288 + PTC_SIZE / 4 | `availability_set` | PTC_SIZE bits | `payload_data_availability_vote[root]`, as `timeliness_set` |
| 288 + 3 * PTC_SIZE / 8 | `availability_value` | PTC_SIZE bits | As `timeliness_value` |
| 288 + PTC_SIZE / 2 | `finalized_root` | Root | `finalized_checkpoint.root` of the block's post-state |

### Rules

- `BlockNode__mem` (320 + PTC_SIZE / 2) bytes: 576 for mainnet, 328 for minimal. Every fork's object has the same layout of its preset.
- A bit vector holds bit k in bit k % 8 of byte k / 8.
- `timely` holds `block_timeliness[root]`: bit `ATTESTATION_TIMELINESS_INDEX`, and in gloas bit `PTC_TIMELINESS_INDEX` too; 0 for the anchor before gloas, both bits for a gloas anchor.
- Gloas: `block_hash` is the bid's `block_hash`, also for the anchor; `payload_status` is the execution engine's answer for the block's own payload, `NOT_VALIDATED` until an envelope gives one.
- `gas_limit`: verify_execution_payload_envelope asserts that the payload's `gas_limit` is the bid's, so it is `store.payloads[root].payload.gas_limit` once is_payload_verified holds (get_max_payload_gas_limit, networking.md).
- `payload_parent`: before gloas, `parent`. Gloas: `parent` when `parent_payload` is `FULL`, else the parent's `payload_parent`. `NODE_NONE` for the anchor.
- Optimistic sync: `payload_status` keeps the execution engine's answer for the payload as a `PayloadValidationStatus` (`PAYLOAD_STATUS_*` of bellatrix p2p-interface.md).
- Before gloas, an `INVALIDATED` node is removed from fork choice ("Consensus engines MUST support removing blocks from fork choice that transition from `NOT_VALIDATED` to `INVALIDATED`"): it and its subtree are not in the tree of get_filtered_node_tree, so get_head never walks to them, and get_weight counts neither the latest messages for them nor a proposer boost of them.
- Gloas optimistic-sync.md: the `full` node of an `INVALIDATED` payload, and every node that descends from it, are removed in the same way; the block's `empty` and `pending` nodes stay. A block descends from such a `full` node exactly when the node of its `payload_parent` is `INVALIDATED`.

## Type `StoreValidator`

What fork choice keeps of one validator.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `latest_epoch` | u64 | The epoch of the latest message; gloas: its slot |
| 8 | `latest_node` | u64 | The node of the latest message, or `NODE_NONE` when there is none |
| 16 | `effective_balance` | u64 | In the justified checkpoint state |
| 24 | `flags` | u64 | `STORE_ACTIVE_UNSLASHED`, `STORE_EQUIVOCATING`, `STORE_IN_REGISTRY`, and in gloas `STORE_PAYLOAD_PRESENT` and `STORE_BOOST_COMMITTEE` |

### Rules

- `StoreValidator__mem` (32) bytes.
- `STORE_PAYLOAD_PRESENT`: the `payload_present` of the latest message.
- `STORE_BOOST_COMMITTEE`: a member of a committee of the slot of the parent of the block of `proposer_boost_root`, in that parent's state; set by lantern_on_block when it sets the boost and the parent is from the previous slot. is_head_weak of should_apply_proposer_boost reads it.

## Type `StoreRoom`

The capacities of a store's parts.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `nodes` | u64 | Capacity of `blocks` |
| 8 | `validators` | u64 | Capacity of `validators` |

## Type `BlockOptions`

What lantern_on_block takes besides the block: the answers of the outside world.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `payload_status` | u64 | `PAYLOAD_STATUS_*`: the execution engine's answer for the payload; gloas: for the envelope's payload |
| 8 | `data_available` | u64 | 1: is_data_available holds for the block; read from deneb to fulu, and by the gloas envelope |
| 16 | `has_pow_block` | u64 | Bellatrix: 1 when get_pow_block(body.execution_payload.parent_hash) is a `PowBlock`, 0 for None |
| 24 | `has_pow_parent` | u64 | Bellatrix: 1 when get_pow_block(pow_block.parent_hash) is a `PowBlock`, 0 for None |
| 32 | `slots_done` | u64 | 1: `state` may be at the block's slot already, as an upgrade at the fork's first slot leaves it; lantern_state_transition gets it |
| 40 | `pow_block` | `PowBlock` (96 bytes) | The PowBlock of `has_pow_block` |
| 136 | `pow_parent` | `PowBlock` (96 bytes) | The PowBlock of `has_pow_parent` |

## Type `ForkChoiceNodeList`

A list of gloas `ForkChoiceNode` values.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the buffer |
| 8 | `offset` | u64 | 24: where the entries start |
| 16 | `count` | u64 | Number of entries |
| 24 | `entries` | `ForkChoiceNode` (16 bytes) each | The nodes |

## Type `ColumnSidecars`

The column sidecars of a block: a standalone asm-ssz Value of List[DataColumnSidecar, NUMBER_OF_COLUMNS].

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the buffer |
| 8 | `sidecars` | PartRef | The nested `DataColumnSidecar` values |

## Test vectors

- consensus-spec-tests v1.7.0-beta.5, `tests/<preset>/<fork>/fork_choice/<handler>/` of altair to gloas, for mainnet and minimal.
  - File: `mainnet.tar.gz` and `minimal.tar.gz` of the release, with the SHA-256 in tests/generator/generate.py.
  - The runner follows `tests/formats/fork_choice/README.md` of the spec: it keeps the block states and checkpoint states, runs the attestations and attester slashings of each valid block after it, and checks `head` with lantern_get_head and `get_proposer_head` with lantern_get_proposer_head at the head and the current slot.
  - Bellatrix: the `pow_block` steps are the PowBlocks of get_pow_block; the runner passes the one whose hash is the payload's parent_hash, and its parent, in `BlockOptions`.
  - Deneb and electra: the `blobs` and `proofs` of a block step go to lantern_is_data_available with the body's blob_kzg_commitments. Fulu: the `columns` of a block step go to lantern_is_data_available.
  - Gloas: an `execution_payload` step goes to lantern_on_execution_payload_envelope with the state of the envelope's block; a `payload_attestation_message` step to lantern_on_payload_attestation_message with `is_from_block` 0. After each valid block, each payload attestation of its body becomes one `PayloadAttestationMessage` for each set bit, from get_ptc of the block's post-state, and goes to lantern_on_payload_attestation_message with `is_from_block` 1, as the format's Condition says.
  - Gloas: the `head` check reads the payload status too; `payload_timeliness_vote` and `payload_data_availability_vote` read the bits of the node.
- consensus-spec-tests v1.7.0-beta.5, `tests/<preset>/<fork>/sync/optimistic/` of bellatrix to fulu: the fork choice format with `payload_status` steps.
  - The runner maps `VALID` to `PAYLOAD_STATUS_VALID`, `SYNCING` and `ACCEPTED` to `NOT_VALIDATED`, `INVALID` and `INVALID_BLOCK_HASH` to `INVALIDATED`, and passes it in `BlockOptions`.
  - For `INVALID` with a `latest_valid_hash`, it first sets `INVALIDATED` with lantern_store_payload_status on each ancestor of the block whose `block_hash` is not that hash, as the spec's test helper `add_optimistic_block` does.
- The fork choice compliance cases of the release, `comptests.tar.gz` with the SHA-256 in tests/generator/generate.py: `tests/minimal/<fork>/fork_choice_compliance/<handler>/` of altair to gloas, as `minimal-<fork>-fork_choice_compliance-<handler>.bin`.
  - Every case has `bls_setting` 2, so `runner-minimal-<fork>-bls-off` runs them.
  - The runner follows the spec's compliance runner (`tests/generators/compliance_runners/fork_choice/runner/test_run.py`): it ignores invalid attestations and attester slashings inside a valid block, and checks `viable_for_head_roots_and_weights` with lantern_get_filtered_node_tree and lantern_get_weight, and lantern_node_weights (node.md) against lantern_get_weight for every node.
  - `FC_UPSTREAM_FAULTS` of tests/runner/runner.c names the one check of the release that the spec contradicts: step 119 of `block_tree_test_5_196133628_1` of gloas expects no `proposer_boost_root` where on_block sets it, since the comptest scheduler ran a block's queued children before the block's own messages (consensus-specs PR 5873, after v1.7.0-beta.5). The runner skips that one check and counts it in a NOTE line.
- The KZG trusted setup: `presets/<preset>/trusted_setups/trusted_setup_4096.json` of the pinned spec, as `<preset>-kzg_setup.bin`.

## Results

<!-- CI generates the tick table for each function here. -->

### `lantern_get_forkchoice_store`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_store_size`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_store_copy`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_store_justified_checkpoint_state`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_get_current_slot`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_get_current_store_epoch`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_ancestor`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_checkpoint_block`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_weight`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_get_filtered_node_tree`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_get_head`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_on_tick`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_on_block`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_validate_merge_block`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_is_valid_terminal_pow_block`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_validate_on_attestation`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_store_target_checkpoint_state`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_on_attestation`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_on_attester_slashing`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_get_proposer_head`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_store_payload_status`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_store_prune`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_is_data_available`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_verify_data_column_sidecar`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_verify_data_column_sidecar_kzg_proofs`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_ancestor`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_attestation_score`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_checkpoint_block`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_committee_fraction`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_filter_tree`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_find_node`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_head`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_on_tick_per_slot`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_u256_lo`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_update_checkpoints`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_update_unrealized_checkpoints`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_validate_attestation`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_weight`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_weights`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |
