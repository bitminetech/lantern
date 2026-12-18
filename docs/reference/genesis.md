# Genesis

The phase0 genesis state.

## Contents

### Functions

- [`lantern_initialize_beacon_state_from_eth1_size`](#function-lantern_initialize_beacon_state_from_eth1_size): the buffer size of a genesis state.
- [`lantern_initialize_beacon_state_from_eth1`](#function-lantern_initialize_beacon_state_from_eth1): the genesis state of an eth1 block and its deposits.
- [`lantern_is_valid_genesis_state`](#function-lantern_is_valid_genesis_state): whether a genesis state may start the chain.
- [`lantern_merkle_add`](#function-lantern_merkle_add): appends a leaf to a deposit tree, as the deposit contract does.
- [`lantern_merkle_root`](#function-lantern_merkle_root): the root of a deposit tree as a list, its length mixed in.
- [`lantern_merkle_zeros`](#function-lantern_merkle_zeros): the zero hashes of the levels of a deposit tree.

## Spec

- Document: [consensus-specs v1.7.0-beta.5](https://github.com/ethereum/consensus-specs/tree/36888ee87b0faa6ad7804b017a0184e8e6e6a1c6/specs/phase0/beacon-chain.md).
- Section: Genesis, phase0. The spec defines genesis in phase0 only.

## Function `lantern_initialize_beacon_state_from_eth1_size`

The bytes that lantern_initialize_beacon_state_from_eth1 needs for deposit_count deposits and room.

### Signature

```
lantern_initialize_beacon_state_from_eth1_size(deposit_count, room, size) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `deposit_count` | input | u64 |
| `room` | input | `StateRoom` |
| `size` | output | u64 |

### Caller must

- Provide 8 readable bytes for `deposit_count`, all 80 readable bytes of [`StateRoom`](state.md#type-stateroom) for `room`, and 8 writable bytes for `size`. Align all three pointers to 8 bytes and keep their full spans within the address space.
- Keep the output span disjoint from both inputs, the code, and the callee's stack. The two read-only inputs may overlap. Supply the core ABI's stack, return address and runtime requirements.
- Keep the borrowed regions mapped and protected from conflicting accesses until return. The internal initializer must establish the same conditions for its private size word.
- Supply any u64 deposit count and any u64 values in the ten room fields. Capacity estimates may exceed protocol entry limits. The pre-call output word may contain any bytes.
- Treat the addresses, deposit count and room as public for this sizing operation. Branches disclose whether the public counts and intermediate sizes overflow. The caller must keep invocation timing and uses of the result within the same disclosure policy.

### Returns

- `LANTERN_OK` when the required size fits a u64. `size` receives that exact little-endian word.
- `LANTERN_INVALID_OVERFLOW` when the exact size exceeds the u64 range. All eight original output bytes are preserved.

### Function does

- Include the Phase 0 fixed fields and the capacities of its six parts in order. Historical roots have stride 32 and Eth1 votes have stride 72. Validators and balances each reserve one entry per deposit plus `room.validators`, with strides 128 and 8. Both pending-attestation parts reserve `room.pending_attestations` entries at the aligned stride for a `PendingAttestation` with the longest aggregation bits.
- All six strides are multiples of eight. The sizing operation includes each part's aligned capacity, including any unused room. It reads only `room.validators`, `room.eth1_data_votes`, `room.historical_roots` and `room.pending_attestations` within the full input.
- Check the count addition, products and total in unsigned arithmetic. A success guarantees the required alignment. The function has no scratch, state or native resource footprint, and no callees.

### Function never

- Reads the previous contents of `size`.
- Makes an OS call.
- Keeps a pointer after it returns.

### Reference

- The [Lean reference](../../lean/Reference/LanternReference/GenesisSize.lean) sizes the Lantern portable layout of [the pinned ETHLIB Phase 0 BeaconState](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Containers/State.lean#L94).
- The pinned [ETHLIB preset bounds](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Preset.lean), [genesis transition and deposit contract limit](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Transition/Genesis.lean#L154), and [checked addition and multiplication](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Uint64.lean#L21) supply the protocol bounds and arithmetic.

### Test vectors

- The [independent direct generator](../../tests/generator/direct/genesis_size.py) computes six individually rounded capacities with unbounded integers. It covers all overflow guards, exact aligned limits, unused room fields, arbitrary output bytes and overlapping read-only inputs. The [direct ABI runner](../../tests/runner/check_genesis_size_vectors.c) also calls the initializer at exact, short and overflowing capacities.
- Phase 0 official genesis initialization vectors for the minimal preset exercise the initializer's sizing call. The releases and hashes are under [Sources](#sources).

### Limits

- Own stack bound is 112 bytes on each ISA, including the x86-64 return slot.
- Modeled instruction bounds are 48 on x86-64, 53 on ARM64 and 68 on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_initialize_beacon_state_from_eth1_size` in the object of phase0, with `_` before it on macOS; `lantern_initialize_beacon_state_from_eth1_size` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: one pointer each for `deposit_count`, `room`, `size`. Return the unsigned status in the integer result register.

### Proofs

- The registered `equal`, `publicTrace` and `controlTrace` statements cover both presets for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_initialize_beacon_state_from_eth1_size/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_initialize_beacon_state_from_eth1_size/Statement.lean), [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_initialize_beacon_state_from_eth1_size/Statement.lean). Each witness supplies an admitted state for its preset.
- The return-delimited machine executions establish the checked result, the unchanged eight output bytes on overflow, preserved input memory and modeled ABI state, permitted stack and data accesses, and equality of memory-access and instruction-address traces for matching public inputs.
- The claims cover Phase 0 scalar and applicable LX placements across Linux, Windows and macOS. The SHA-accelerated Phase 0 test runners use identical sizing bytes. The [linked checker](../../tests/runner/check_genesis_size_linked.py) verifies the exact loaded instruction span and the initializer's call transfer using the artifact's resolved addresses. On RV64 it also checks the instruction fetch span under the Sail RAM address translation.
- The baseline assumes the pinned ISA models, assemblers and native linkers, correct loading of the bound code, and the ABI and memory conditions above. The three models execute this sizer without an OS operation or external callee.

## Function `lantern_initialize_beacon_state_from_eth1`

The genesis state: genesis_time, fork, eth1_data and randao_mixes from the eth1 block, each deposit processed against the deposit root of the deposits up to it, the activations, and genesis_validators_root.

### Signature

```
lantern_initialize_beacon_state_from_eth1(eth1_block_hash, eth1_timestamp, deposits, deposit_count, room, config, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `eth1_block_hash` | input | Bytes32 |
| `eth1_timestamp` | input | u64 |
| `deposits` | input | `deposit_count` `Deposit` values, one after another |
| `deposit_count` | input | u64 |
| `room` | input | `StateRoom` |
| `config` | input | `Config` |
| `scratch` | scratch | `Scratch` |
| `out` | output | `BeaconState` of phase0 |

### Returns

- `LANTERN_OK`: `out` holds the genesis state.
- `LANTERN_BUFFER_TOO_SMALL`: the `size` of `out` is below what lantern_initialize_beacon_state_from_eth1_size gives, or `scratch` is short.
- `LANTERN_INVALID_OVERFLOW`: Genesis sizing exceeds the Uint64 range, or eth1_timestamp + GENESIS_DELAY exceeds that range. Sizing overflow is returned before reading the sizing result or writing `out` or `scratch`. When sizing succeeds, insufficient output or scratch capacity takes precedence over timestamp overflow.
- The failed check of a deposit in lantern_process_deposit, which the spec asserts.

### Caller must

- `scratch` is S(k) of [Type Scratch](helpers.md#type-scratch), with k under Limits.
- The `size` field of `out` is its buffer size.
- `config` is a [`Config`](helpers.md#type-config); this section reads its GENESIS_FORK_VERSION, GENESIS_DELAY, MIN_GENESIS_TIME and MIN_GENESIS_ACTIVE_VALIDATOR_COUNT.

### Function does

- The deposit root of each step is the root of the list of the deposits' data up to it, of DEPOSIT_CONTRACT_TREE_DEPTH levels with its length mixed in, kept as the deposit contract keeps it: one branch node for each level.
- genesis_validators_root is the root of the validators as a list of VALIDATOR_REGISTRY_LIMIT entries, kept the same way.
- Writes into `out` a valid phase0 `BeaconState` value: the fixed part, then the parts in field order, each with the room of `room` ([`StateRoom`](state.md#type-stateroom)) as lantern_beacon_state_copy gives; the validator lists also get one entry for each deposit.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 192 bytes on x86-64 (return address included), 192 bytes on ARM64, 176 bytes on RISC-V.
- Scratch: the scratch of lantern_process_deposit, plus about 2.6 KiB for the trees and an empty `BeaconBlockBody`.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_initialize_beacon_state_from_eth1` in the object of phase0, with `_` before it on macOS; `lantern_initialize_beacon_state_from_eth1` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `eth1_block_hash`, `eth1_timestamp`, `deposits`, `deposit_count`, `room`, `config`, `scratch`, `out`.

## Function `lantern_is_valid_genesis_state`

genesis_time >= MIN_GENESIS_TIME, and at least MIN_GENESIS_ACTIVE_VALIDATOR_COUNT validators active at GENESIS_EPOCH.

### Signature

```
lantern_is_valid_genesis_state(state, config, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `config` | input | [`Config`](helpers.md#type-config) |
| `out` | output | u64: 1 or 0 |

### Returns

- `LANTERN_OK`, always: `out` is 1 or 0.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- The `size` field of `out` is its buffer size.
- `config` is a [`Config`](helpers.md#type-config); this section reads its GENESIS_FORK_VERSION, GENESIS_DELAY, MIN_GENESIS_TIME and MIN_GENESIS_ACTIVE_VALIDATOR_COUNT.

### Function does

- Writes `1` (true) or `0` (false) as a 64-bit unsigned integer to `out`, matching `EthLib.Consensus.Transition.Genesis.isValidGenesisState` (`genesis_time >= MIN_GENESIS_TIME` and at least `MIN_GENESIS_ACTIVE_VALIDATOR_COUNT` validators active at `GENESIS_EPOCH`, i.e., `activation_epoch <= 0 < exit_epoch`).
- Returns `LANTERN_OK` (`0`) always.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_is_valid_genesis_state` in the object of phase0, with `_` before it on macOS; `lantern_is_valid_genesis_state` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `config`, `out`.

### Reference

- `lean/Reference/LanternReference/IsValidGenesisState.lean`: `Lantern.Reference.IsValidGenesisState.spec` backed by `ImportedEthLib` (`EthLib.Consensus.Transition.Genesis.isValidGenesisState`), with `Lantern.Reference.IsValidGenesisState.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_is_valid_genesis_state.Equal`): `Lantern.X86_64.lantern_is_valid_genesis_state.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 15 + 10 * validatorsCount`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_is_valid_genesis_state.Equal`): `Lantern.ARM64.lantern_is_valid_genesis_state.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 20 + 9 * validatorsCount`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_is_valid_genesis_state.Equal`): `Lantern.RISCV64.lantern_is_valid_genesis_state.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 21 + 9 * validatorsCount`, `stackBound = 0`).

## Function `lantern_merkle_add`

Appends a leaf to the 40-level Merkle frontier used during genesis.

### Signature

```
lantern_merkle_add(tree, leaf) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `tree` | state | 1288 bytes. One little-endian `u64` leaf count followed by 40 branch hashes of 32 bytes each. |
| `leaf` | input | 32-byte leaf hash |

### Returns

- `LANTERN_OK` (0) after updating the frontier.

### Caller must

- Supply an 8-byte aligned, readable and writable 1288-byte `tree` and an 8-byte aligned, readable 32-byte `leaf`. Both ranges must fit the address space and be byte-disjoint.
- Supply the stack and satisfy the register, memory, and code-load entry requirements of the core ABI. The mutable tree must remain exclusively owned during the call. The leaf must remain readable and protected from concurrent writers.

### Function does

- Increments the leaf count modulo `2^64`. It treats the append as a carry, hashing the branch root on the left with the carried root on the right at each even shifted count.
- Stores the carried root at the first odd shifted count within the 40 levels. For a carry that exhausts the levels, the branch hashes retain their previous values.
- Treats the leaf count, branch hashes, and input leaf as public data. The carry determines the loop length and SHA calls.

### Function never

- Modifies the leaf or memory outside the tree and owned stack.
- Makes an OS call or keeps a pointer after returning.

### Effects

- The only persistent effect is the tree update. The SHA wrapper uses a fixed 64-byte input and completes within the call.

### Limits

- The carry visits at most 40 levels and makes at most 40 SHA-256 calls.
- Each ISA uses 208 bytes for the caller frame, including the return slot on x86-64. The complete call uses at most 864 bytes on x86-64, 768 on ARM64, and 832 on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_merkle_add`, local to its Phase0 object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `tree`, `leaf`.

### Reference

- [Lantern.Reference.MerkleAdd.spec](../../lean/Reference/LanternReference/MerkleAdd.lean) defines the byte layout and state update.
- [Reference adapter equivalence](../../lean/Reference/LanternReference/MerkleAddEthLib.lean) proves that the branch update agrees with the generic [EthLib Merkle climb](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Cryptography/Merkle/Tree.lean) and [EthLib parent hash](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/DepositTree.lean). The adapter supplies the level count and flat frontier representation.

### Proofs

- The `equal` statement covers reference behaviour, ABI preservation, memory effects, termination and bounds. [x86-64 statement](../../tests/runner/lean/Registered/X86_64/lantern_merkle_add/Statement.lean), [ARM64 statement](../../tests/runner/lean/Registered/ARM64/lantern_merkle_add/Statement.lean), [RISC-V statement](../../tests/runner/lean/Registered/RISCV64/lantern_merkle_add/Statement.lean).

### Test vectors

- [Direct Merkle vectors](../../tests/generator/merkle_add.py) use Python's SHA-256 and the documented binary carry rule. They cover carry lengths, the 40-level frontier limit, and 64-bit wrap. The Linux runner checks the returned status, preserved registers, stack, state bytes and guards on both presets. It uses a test-only visibility change. The Lean runner compares each case against the reference and the EthLib adapter. [Linux runner](../../tests/runner/merkle_add.sh), [Lean runner](../../tests/runner/lean/MerkleAddVectors.lean).
- Official minimal Phase0 genesis initialization vectors exercise the helper through beacon-state initialization. The pinned release and archive checksum are listed under Test vectors below.
- The linked-image check starts at both calls in Phase0 beacon-state initialization and checks the signed relocations and reachable instruction bytes through the SHA wrapper and crypto body in each shipping target. [Linked-image check](../../tests/runner/check_merkle_add_linked.py).

## Function `lantern_merkle_root`

Compute the SSZ list root for the deposit or validator frontier.

### Signature

```
lantern_merkle_root(tree, zeros, depth, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `tree` | input | 1288 bytes holding the little-endian u64 count followed by 40 roots |
| `zeros` | input | 1280 bytes holding the 40 zero roots from `lantern_merkle_zeros` |
| `depth` | input | pointer to a u64 level count from 0 through 40 |
| `out` | output | 32 bytes |

### Caller must

- Pass four eight-byte-aligned pointers with the full extents listed above.
- Keep the output separate from all inputs.
- Supply zero roots in increasing level order, starting with 32 zero bytes.

### Function does

- Start with the level-zero empty root. For each level below the requested depth, use the corresponding count bit to choose a frontier root on the left or a zero root on the right.
- Hash each pair through `lantern_sr_hash`. Mix in the original count as a 32-byte little-endian integer, write the resulting root and return `LANTERN_OK`.
- Use 32 levels for deposits and 40 for validators at the two genesis call sites.

### Function never

- Changes the input frontier or retains any pointer.
- Makes an OS call.

### Limits

- The function uses 256 bytes of stack on each ISA, including the incoming return address on x86-64.
- Including callees, the stack bound is 784 bytes on x86-64, 688 on ARM64 and 752 on RISC-V.
- The depth and count are public. The trace is independent of the remaining input bytes.

### ABI

- Role: L0.
- Symbol: `lantern_merkle_root`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `tree`, `zeros`, `depth`, `out`.

## Function `lantern_merkle_zeros`

The zero hashes of the levels of a deposit tree.

### Signature

```
lantern_merkle_zeros(table, zeros) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | first 40 zero roots in the read-only SSZ table |
| `zeros` | output | `MERKLE_DEPTH` hashes of 32 bytes |

### Caller must

Both arguments point to disjoint 8-byte aligned regions of 1,280 bytes. The initializer supplies the linked zero-root table. The output need not be initialized.

### Function does

- Writes the zero hash of each level 0 to `MERKLE_DEPTH` - 1.

### Returns

- `LANTERN_OK` after writing all 40 hashes in level order.

### Effects

- All data is public. Only the output may change.

### Function never

- Reads the original output or calls another function.

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_merkle_zeros`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `table`, `zeros`.


### Reference

The [contract](../../lean/Reference/LanternReference/MerkleZeros.lean) specifies each output byte using [ETHLIB zeroNode](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/DepositTree.lean) for levels 0 through 39. The [shared proof](../../lean/Proofs/LanternProofs/MerkleZeros.lean) reconstructs the hashes from the 160 word writes and proves that other memory is unchanged.

### Proofs

- Expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_merkle_zeros/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_merkle_zeros/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_merkle_zeros/Statement.lean) cover both Phase 0 presets.
- The [linked checker](../../tests/runner/check_merkle_zeros_linked.py) verifies the body, the initializer's argument setup and continuation, and the relocated table address. It checks the read-only mapping and compares all 1,280 bytes against the SHA-256 recurrence starting with 32 zero bytes.
- The [generator](../../tests/generator/merkle_zeros.py) computes the expected hashes. The [reference runner](../../tests/runner/merkle_zeros_reference.sh) checks them against ETHLIB. The [binary harness](../../tests/runner/merkle_zeros.c) checks status, register preservation, output bytes and guards.

### Performance

Reusing the SSZ table removes 39 SHA-256 calls. On Linux x86-64, mainnet Phase 0, the median time per call fell from 12,374.6 ns to 13.1 ns. Ten alternating pairs of 1,000 calls after a warm-up pair gave ranges of 12,324.9–12,535.3 ns and 12.8–13.4 ns, respectively, on logical CPU 12 of an AMD EPYC 4345P. These timings cover the warm-table workload on this processor.

## Test vectors

- consensus-spec-tests v1.7.0-beta.5, `tests/minimal/phase0/genesis/initialization/` and `genesis/validity/`.
  - File: `minimal.tar.gz` of the release, with the SHA-256 in tests/generator/generate.py.

## Results

<!-- CI generates the tick table for each function here. -->

### `lantern_initialize_beacon_state_from_eth1_size`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_initialize_beacon_state_from_eth1`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_is_valid_genesis_state`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_merkle_add`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_merkle_root`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_merkle_zeros`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |
