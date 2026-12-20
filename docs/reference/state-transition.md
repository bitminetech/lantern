# State transition

Apply blocks and advance slots.

## Contents

### Functions

- [`lantern_state_transition`](#function-lantern_state_transition): applies a signed block to a state.
- [`lantern_verify_block_signature`](#function-lantern_verify_block_signature): checks the proposer's signature of a block.
- [`lantern_process_slots`](#function-lantern_process_slots): advances a state to a later slot.
- [`lantern_process_slot`](#function-lantern_process_slot): caches the roots of one slot.
- [`lantern_slots_room`](#function-lantern_slots_room): whether a state has the room, and a scratch the bytes, to process slots up to a slot.
- [`lantern_block_room`](#function-lantern_block_room): whether a state has room for the appends of a block body.
- [`lantern_parent_room`](#function-lantern_parent_room): whether a state has room for the appends of lantern_apply_parent_execution_payload.
- [`lantern_block_scratch`](#function-lantern_block_scratch): the scratch that lantern_process_block needs for a block body.
- [`lantern_requests_room`](#function-lantern_requests_room): whether a state has room for the appends of the execution requests of a block body.

### Types

- [`TransitionOptions`](#type-transitionoptions): the spec's validate_result, and the engine's answer.

## Spec

- Document: [consensus-specs v1.7.0-beta.5](https://github.com/ethereum/consensus-specs/tree/36888ee87b0faa6ad7804b017a0184e8e6e6a1c6/specs/phase0/beacon-chain.md).
- Section: Beacon chain state transition function, phase0, with the blocks and epochs of each fork.

## Function `lantern_state_transition`

process_slots to the block's slot; with validate_result, the block signature check; process_block; with validate_result, the state root check. With `slots_done` 1 and a state at the block's slot already, no process_slots: `fork.md` of each fork runs its upgrade inside process_slots, as the slot reaches the fork's first slot, and lantern's upgrade writes a new state there (lantern_upgrade_to_<fork>), so a block at the fork's first slot goes on from that state.

### Signature

```
lantern_state_transition(state, signed_block, options, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `signed_block` | input | `SignedBeaconBlock` |
| `options` | input | `TransitionOptions` |
| `config` | input | `Config` |
| `scratch` | scratch | `Scratch` |
| `result` | output | `Result` |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID` or the first failed check.
- `LANTERN_BUFFER_TOO_SMALL`: scratch, or room for the slots' epochs and the block's appends, is short. Checked before the state changes.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- The state root of the check is lantern_state_root with the `StateCache` at `CONFIG_STATE_CACHE` of `config`.
- Checks the scratch and the room of `state` before any change to `state`.
- Before process_block: lantern_block_sigs (block-processing.md), so the attestation checks of the block read their answers from the SigTable; after it, the SigTable's `used` as it was before.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 160 bytes on ARM64, 160 bytes on RISC-V.
- Scratch: the most of lantern_process_slots and lantern_process_block.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_state_transition` in the object of every fork, with `_` before it on macOS; `lantern_state_transition` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `signed_block`, `options`, `config`, `scratch`, `result`.

## Function `lantern_verify_block_signature`

bls.Verify(proposer pubkey, signing root of the block in the proposer domain of the current epoch, signature).

### Signature

```
lantern_verify_block_signature(state, signed_block, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `signed_block` | input | `SignedBeaconBlock` |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | u64: 1 or 0 |

### Returns

- `LANTERN_OK`: `out` holds 1 or 0.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short.
- `LANTERN_INVALID_VALIDATOR_INDEX`: the proposer index names no validator.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Each block, body and operation argument is a valid asm-ssz Value of its type.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 208 bytes on x86-64 (return address included), 208 bytes on ARM64, 208 bytes on RISC-V.
- Scratch: S(0).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_verify_block_signature` in the object of every fork, with `_` before it on macOS; `lantern_verify_block_signature` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `signed_block`, `scratch`, `out`.

## Function `lantern_process_slots`

process_slot for each slot up to slot, with process_epoch at the end of each epoch.

### Signature

```
lantern_process_slots(state, slot, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `slot` | input | u64 |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `result` | output | [`Result`](helpers.md#type-result) |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, `LANTERN_INVALID_SLOT` when slot is not after state.slot, or the failed check of an epoch.
- `LANTERN_BUFFER_TOO_SMALL`: scratch, or room for the epochs crossed, is short. Checked before the state changes.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Checks the scratch and the room of `state` before any change to `state`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.
- Scratch: as lantern_process_epoch.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_slots` in the object of every fork, with `_` before it on macOS; `lantern_process_slots` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `slot`, `config`, `scratch`, `result`.

## Function `lantern_process_slot`

Stores the state root, fills the latest header's state root when it is zero, and stores the header's root; gloas also clears the next slot's payload availability.

### Signature

```
lantern_process_slot(state, config, scratch) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |

### Returns

- `LANTERN_OK`: done.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short; the state is unchanged.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.

### Function does

- Gloas: then execution_payload_availability[(state.slot + 1) % SLOTS_PER_HISTORICAL_ROOT] = 0.
- The state root is lantern_state_root with the `StateCache` at `CONFIG_STATE_CACHE` of `config`; the header root, `ssz_hash_tree_root` of asm-ssz.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 160 bytes on ARM64, 160 bytes on RISC-V.
- Scratch: S(0).

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_process_slot` in the object of every fork, with `_` before it on macOS; `lantern_process_slot` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `config`, `scratch`.

## Function `lantern_slots_room`

Checks whether the state and scratch buffers have enough room to advance to a target slot.

### Signature

```
lantern_slots_room(state, slot, scratch, extra, epochs) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` for the selected preset and fork |
| `slot` | input | Target slot as a little-endian u64 |
| `scratch` | input | [Scratch](helpers.md#type-scratch) with its byte capacity in the first word |
| `extra` | input | Caller’s minimum scratch capacity in bytes as a little-endian u64 |
| `epochs` | output | Number of epoch boundaries crossed as a little-endian u64 |

### Returns

- `LANTERN_OK` means the capacity checks passed and the function wrote `epochs`.
- `LANTERN_BUFFER_TOO_SMALL` leaves `epochs` unchanged.

### Caller must

- Supply aligned pointers to valid buffers. Reserve eight bytes for each u64. The output must be disjoint from all inputs.
- Supply a valid state with ordered, in-range part offsets and list lengths. Phase 0 pending attestations have aligned, size-prefixed entries.
- Set the scratch header to its available byte count, including the header itself. All inputs are public.

### Function does

- Counts epoch and historical batch boundaries separately. Each count is zero when the target precedes the current slot.
- Checks space for historical roots or summaries. From Electra onward, it budgets for registry growth from pending deposits. Gloas also reserves space for builder pending withdrawals for every epoch crossed.
- Checks the greater of the caller’s minimum and the slot-processing scratch requirement. In Phase 0, crossing an epoch also requires space to copy current pending attestations into the previous list.

### Function never

- Calls another function or makes an OS call.
- Writes outside `epochs` or retains a pointer after returning.

### Limits

- Stack usage is 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V.
- The instruction bound is 96 plus 32 per capacity row and 12 per current Phase 0 pending attestation.

### ABI

- Local L0 symbol `lantern_slots_room` uses the core convention in section 6 of ARCHITECTURE.md.
- Pass pointers in the order `state`, `slot`, `scratch`, `extra`, `epochs`. The status is returned in rax, x0 or a0.

### Reference

- The [capacity reference](../../lean/Reference/LanternReference/SlotsRoom.lean) uses ETHLIB’s epoch calculation and preset bounds with Lantern’s state layout. The [reference vectors](../../tests/runner/lean/SlotsRoomVectors.lean) cover both presets and all eight forks.
- The [linked checks](../../tests/runner/check_slots_room_linked.py) bind the code, table and calls from `lantern_process_slots` and `lantern_state_transition` on all seven targets.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_slots_room/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_slots_room/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_slots_room/Statement.lean) cover the result, failure behavior, ABI, frame, access and control traces, bounds, effects and non-vacuity.

## Function `lantern_block_room`

Whether a state has room for the appends of a block body.

### Signature

```
lantern_block_room(state, body) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `body` | input | `BeaconBlockBody` |

### Returns

- `LANTERN_OK`: the room is there.
- `LANTERN_BUFFER_TOO_SMALL`: it is not.

### Caller must

- Supply aligned, live, readable values with independent accessible extents, accurate size headers and in-range PartRefs for the selected preset and fork. The state’s existing entries fit in their parts. Both buffers may have no unused room.
- The caller establishes the public state and body layouts, including the nested Phase 0 attestation lengths and the request and bid offsets. The loader maps the checked read-only descriptor and code at their linked relative addresses.
- Counts, sizes, addresses and status are public. The caller controls preparation, invocation timing and use of the status.

### Function does

- Reserves one Eth1 data vote. Through Electra, reserves a validator and its parallel list entries for each Eth1 deposit. From Fulu, no Eth1 deposits can be appended. `lantern_process_operations` separately rejects a nonempty deposit list.
- In Phase 0, walks both pending attestation lists and reserves one maximum-size pending entry per body attestation in each list.
- For Electra and Fulu, checks the reservations of `lantern_requests_room`. Electra includes each extra Eth1 deposit.
- For Gloas, checks the parent request reservations of `lantern_parent_room`, the size of the bid message and the full payload withdrawal capacity. The last two checks use the capacities of the replacement values.
- Returns success exactly when all applicable reservations fit.

### Function never

- Writes memory, keeps a pointer, calls another function or invokes the OS.

### Effects

- None. Both input values remain byte-for-byte unchanged on either return.

### Limits

- The stack bound is 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V.
- The instruction bound is 256 plus 12 per existing entry in the two Phase 0 pending attestation lists.

### ABI

- Role: L0.
- Symbol: `lantern_block_room`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `body`.

### Reference

- The [capacity reference](../../lean/Reference/LanternReference/BlockRoom.lean) uses Lantern’s portable state layout and ETHLIB’s preset bounds. Its two growth theorems relate the reservations to ETHLIB execution requests.
- The [reference check](../../tests/runner/lean/BlockRoomVectors.lean) evaluates 512 capacity cases across all eight forks and both presets. The [guarded runner](../../tests/runner/block_room.c) places the read-only input projections against both ends of their mappings.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_block_room/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_block_room/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_block_room/Statement.lean) cover the status, input preservation, ABI, effects, bounds, two-run access and control traces, and non-vacuity.
- The [linked checker](../../tests/runner/check_block_room_linked.py) checks every instruction and descriptor word, address calculation, caller setup, call destination and status test in `lantern_process_block` and `lantern_state_transition` across seven targets.

## Function `lantern_parent_room`

Whether a state has room for the appends of lantern_apply_parent_execution_payload.

### Signature

```
lantern_parent_room(query) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `query` | input | 15 little-endian u64 words describing the state lists and request counts |

### Returns

- `LANTERN_OK`: the room is there.
- `LANTERN_BUFFER_TOO_SMALL`: it is not.

### Caller must

- Provide a readable, 8-byte aligned 120-byte query that fits in the address space.
- Copy the offset and current count of each part in order from the Gloas state. The five parts are pending deposits, pending partial withdrawals, pending consolidations, builders and builder pending withdrawals. Follow them with the offset of the latest execution payload bid.
- The offsets are nondecreasing. The current entries fit between consecutive offsets at strides of 192, 24, 16, 96 and 40 bytes respectively.
- Supply the four parent request counts in order of deposits, withdrawals, consolidations and builder deposits. Each reservation below is less than 2^58 entries, as follows from the space occupied by valid requests.

### Function does

- Counts a pending deposit for each deposit request and for the excess of each switch to compounding (a consolidation request), a pending partial withdrawal for each withdrawal request, a pending consolidation for each consolidation request, a builder for each builder deposit request, and one builder pending withdrawal.

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_parent_room`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `query`.

### Reference

- [ParentRoom](../../lean/Reference/LanternReference/ParentRoom.lean) relates the list capacities to ETHLIB Gloas execution request counts.

## Function `lantern_block_scratch`

The scratch that lantern_process_block needs for a block body.

### Signature

```
lantern_block_scratch(query, size) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `query` | input | seven little-endian u64 words |
| `size` | output | u64, bytes including the size field |

### Returns

- `LANTERN_OK` on every valid call.

### Caller must

- Supply disjoint, 8-byte aligned buffers of 56 readable and 8 writable bytes.
- In order, supply the validator count bound n, attestation base A, sync base S, withdrawals space W, payload attestation space P, transaction bytes T and transaction base B. Set unused fields to zero.
- Use n below 2^57, A and S below 2^32 and T + B below 2^64. From Bellatrix through Fulu the callers check the transaction sum before the call and return `LANTERN_BUFFER_TOO_SMALL` on overflow.
- Use the current count in lantern_process_block. In lantern_state_transition add the maximum pending deposits per epoch times the epochs crossed from Electra onward.

### Function does

- Writes the maximum of A + 80n, S + 8n, W, P and T + B. The ten attestation lists and the sync list each reserve eight bytes per validator. Sequential steps reuse the same buffer.

### Function never

- Calls another function.
- Writes outside `size`.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_block_scratch`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `query`, `size`.

## Function `lantern_requests_room`

Whether a state has room for the appends of the execution requests of a block body.

### Signature

```
lantern_requests_room(query) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `query` | input | 14 little-endian u64 words giving the state layout and append counts |

### Returns

- `LANTERN_OK`: the room is there.
- `LANTERN_BUFFER_TOO_SMALL`: it is not.

### Caller must

- Supply a readable, 8-byte aligned 112-byte query that fits in the address space. All fields and the status are public.
- Provide three (offset, count) pairs for pending deposits, partial withdrawals and consolidations, then the state length. The offsets up to the state length are nondecreasing and the current entries fit at strides of 192, 24 and 16 bytes respectively.
- Follow with the Eth1 vote offset and count, then the validator offset. The vote region ends at the validator offset and holds the current votes at a stride of 72 bytes.
- End with the deposit, withdrawal and consolidation request counts, then the extra Eth1 deposit count (zero in Fulu). Each total reservation below must be less than 2^58 entries.

### Function does

- Checks room for one Eth1 vote and one pending deposit per extra deposit, deposit request and possible switch to compounding.
- Reserves one partial withdrawal per withdrawal request and one pending consolidation per consolidation request.
- Returns success exactly when the four regions have sufficient room.

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_requests_room`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `query`.

### Reference

- [RequestsRoom](../../lean/Reference/LanternReference/RequestsRoom.lean) relates the four capacities to ETHLIB execution request counts and the extra Eth1 deposits.

## Type `TransitionOptions`

The spec's validate_result, the answer of the execution engine to the block's payload, and whether the slots ran.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `validate_result` | u64 | 1: check the block signature and the state root |
| 8 | `execution_valid` | u64 | 1: the execution engine accepts the payload |
| 16 | `slots_done` | u64 | 1: a state at the block's slot runs no process_slots, as after an upgrade at the fork's first slot |

### Rules

- 24 bytes.

## Test vectors

- consensus-spec-tests v1.7.0-beta.5, `tests/<preset>/<fork>/sanity/slots/`, `sanity/blocks/`, `finality/finality/` and `random/random/` of each fork, for mainnet and minimal.
  - File: `mainnet.tar.gz` and `minimal.tar.gz` of the release, with the SHA-256 in tests/generator/generate.py.

## Results

<!-- CI generates the tick table for each function here. -->

### `lantern_state_transition`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_verify_block_signature`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_process_slots`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_process_slot`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_slots_room`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_block_room`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_block_scratch`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_requests_room`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |
