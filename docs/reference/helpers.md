# Beacon chain helpers

Shuffling, domains and signing roots.

## Contents

### Functions

- [`lantern_integer_squareroot`](#function-lantern_integer_squareroot): the integer square root.
- [`lantern_saturating_sub`](#function-lantern_saturating_sub): a minus b, or 0.
- [`lantern_is_active_validator`](#function-lantern_is_active_validator): whether a validator is active in an epoch.
- [`lantern_is_eligible_for_activation_queue`](#function-lantern_is_eligible_for_activation_queue): whether a validator may join the activation queue.
- [`lantern_is_eligible_for_activation`](#function-lantern_is_eligible_for_activation): whether a validator may be activated.
- [`lantern_is_slashable_validator`](#function-lantern_is_slashable_validator): whether a validator may be slashed in an epoch.
- [`lantern_is_compounding_withdrawal_credential`](#function-lantern_is_compounding_withdrawal_credential): whether credentials have the compounding prefix.
- [`lantern_has_compounding_withdrawal_credential`](#function-lantern_has_compounding_withdrawal_credential): whether a validator has compounding credentials.
- [`lantern_get_max_effective_balance`](#function-lantern_get_max_effective_balance): the most effective balance a validator may have.
- [`lantern_compute_epoch_at_slot`](#function-lantern_compute_epoch_at_slot): the epoch of a slot.
- [`lantern_compute_start_slot_at_epoch`](#function-lantern_compute_start_slot_at_epoch): the first slot of an epoch.
- [`lantern_compute_activation_exit_epoch`](#function-lantern_compute_activation_exit_epoch): the epoch when an activation or exit takes effect.
- [`lantern_is_valid_merkle_branch`](#function-lantern_is_valid_merkle_branch): checks a Merkle branch.
- [`lantern_get_current_epoch`](#function-lantern_get_current_epoch): the epoch of the state.
- [`lantern_get_previous_epoch`](#function-lantern_get_previous_epoch): the epoch before, or 0.
- [`lantern_get_block_root_at_slot`](#function-lantern_get_block_root_at_slot): a recent block root by slot.
- [`lantern_get_block_root`](#function-lantern_get_block_root): the block root at the start of an epoch.
- [`lantern_get_randao_mix`](#function-lantern_get_randao_mix): the RANDAO mix of an epoch.
- [`lantern_get_active_validator_indices`](#function-lantern_get_active_validator_indices): the active validators of an epoch.
- [`lantern_get_total_balance`](#function-lantern_get_total_balance): the sum of effective balances of a set.
- [`lantern_get_total_active_balance`](#function-lantern_get_total_active_balance): the sum of effective balances of the active validators.
- [`lantern_increase_balance`](#function-lantern_increase_balance): adds to a balance.
- [`lantern_decrease_balance`](#function-lantern_decrease_balance): subtracts from a balance, down to 0.
- [`lantern_has_flag`](#function-lantern_has_flag): whether a participation flag is set.
- [`lantern_add_flag`](#function-lantern_add_flag): sets a participation flag.
- [`lantern_get_finality_delay`](#function-lantern_get_finality_delay): epochs since finality.
- [`lantern_is_in_inactivity_leak`](#function-lantern_is_in_inactivity_leak): whether the chain leaks.
- [`lantern_get_eligible_validator_indices`](#function-lantern_get_eligible_validator_indices): the validators that get rewards and penalties.
- [`lantern_get_unslashed_participating_indices`](#function-lantern_get_unslashed_participating_indices): the unslashed active validators with a flag.
- [`lantern_get_base_reward_per_increment`](#function-lantern_get_base_reward_per_increment): the base reward of one balance increment.
- [`lantern_get_base_reward`](#function-lantern_get_base_reward): the base reward of a validator.
- [`lantern_compute_shuffled_permutation`](#function-lantern_compute_shuffled_permutation): the swap or not shuffle of 0 to index_count - 1.
- [`lantern_compute_shuffled_index`](#function-lantern_compute_shuffled_index): where one index lands in the shuffle.
- [`lantern_get_seed`](#function-lantern_get_seed): the seed of an epoch for a domain type.
- [`lantern_compute_proposer_index`](#function-lantern_compute_proposer_index): picks one proposer, weighted by effective balance.
- [`lantern_compute_balance_weighted_selection`](#function-lantern_compute_balance_weighted_selection): size candidates drawn by effective balance, with repeats, from indices in order or shuffled.
- [`lantern_compute_proposer_indices`](#function-lantern_compute_proposer_indices): the proposers of each slot of an epoch.
- [`lantern_get_beacon_proposer_indices`](#function-lantern_get_beacon_proposer_indices): the proposers of an epoch from the state.
- [`lantern_compute_fork_data_root`](#function-lantern_compute_fork_data_root): the root of a ForkData.
- [`lantern_compute_domain`](#function-lantern_compute_domain): a signature domain.
- [`lantern_get_domain`](#function-lantern_get_domain): the domain of the state's fork for an epoch.
- [`lantern_compute_signing_root`](#function-lantern_compute_signing_root): the root that a signature signs.
- [`lantern_sha256_short`](#function-lantern_sha256_short): SHA-256 of at most 96 bytes.

### Types

- [`Config`](#type-config): the run time config values.
- [`Scratch`](#type-scratch): work memory.
- [`IndexList`](#type-indexlist): a list of u64 numbers.
- [`Result`](#type-result): the outcome of the spec checks of a function that changes a state.

## Spec

- Document: [consensus-specs v1.7.0-beta.5](https://github.com/ethereum/consensus-specs/tree/36888ee87b0faa6ad7804b017a0184e8e6e6a1c6/specs), each function at its definition in the fork of its object (include/forks.inc).
- Section: Helper functions of `beacon-chain.md` in phase0, altair, electra and fulu.

## Function `lantern_integer_squareroot`

The largest x with x * x at most n.

### Signature

```
lantern_integer_squareroot(n, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `n` | input | u64 |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`, always.

### Caller must

- `n` points to a readable 8-byte little-endian unsigned 64-bit integer (`u64`), 8-byte aligned and non-wrapping (`Fits n 8`).
- `out` points to a writable 8-byte region, 8-byte aligned, non-wrapping (`Fits out 8`), and apart from `[n, n + 8)` (`Apart n 8 out 8`).

### Function does

- Reads the 64-bit unsigned integer at `n`.
- Writes `4294967295` when `n` is `2^64 - 1`, else runs the spec's Newton loop (`EthLib.Base.Uint64.integerSquareroot`) and writes the largest `x` with `x * x <= n` as a little-endian `u64` to `out`.
- Leaves every byte outside `[out, out + 8)` unchanged and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_integer_squareroot` in the object of every fork, with `_` before it on macOS; `lantern_integer_squareroot` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `n`, `out`.

### Reference

- `Lantern.Reference.IntegerSquareroot` (`lean/Reference/LanternReference/IntegerSquareroot.lean`), backed by `EthLib.Base.Uint64.integerSquareroot` (`ImportedEthLib`).

### Proofs

The proofs cover the maximum input separately. For every other input they trace each Newton iteration, including the final comparison. The public input determines the full sequence of instruction addresses.

- The [x86-64 statements](../../tests/runner/lean/Registered/X86_64/lantern_integer_squareroot/Statement.lean) and [proofs](../../lean/Proofs/LanternProofs/X86_64/lantern_integer_squareroot/Equal.lean) cover `equal`, `publicTrace`, `controlTrace` and `nonVacuity` with a bound of 652 instructions.
- The [ARM64 statements](../../tests/runner/lean/Registered/ARM64/lantern_integer_squareroot/Statement.lean) and [proofs](../../lean/Proofs/LanternProofs/ARM64/lantern_integer_squareroot/Equal.lean) cover `equal`, `publicTrace`, `controlTrace` and `nonVacuity` with a bound of 459 instructions.
- The [RISC-V statements](../../tests/runner/lean/Registered/RISCV64/lantern_integer_squareroot/Statement.lean) and [proofs](../../lean/Proofs/LanternProofs/RISCV64/lantern_integer_squareroot/Equal.lean) cover `equal`, `publicTrace`, `controlTrace` and `nonVacuity` with a bound of 394 instructions.

## Function `lantern_saturating_sub`

a - b when a > b, else 0.

### Signature

```
lantern_saturating_sub(a, b, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `a` | input | u64 |
| `b` | input | u64 |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`, always.

### Caller must

- Pass valid, readable 8-byte pointers for `a` and `b` and a valid, writable 8-byte pointer for `out`, each 8-byte aligned (`a % 8 == 0`, `b % 8 == 0`, `out % 8 == 0`) and fitting within 64-bit address space (`Fits addr 8`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Reads the 8-byte little-endian unsigned 64-bit integers at `a` and `b`, writes `(if a > b then a - b else 0)` (`EthLib.Base.Uint64.saturatingSub`) as an 8-byte little-endian `u64` to `out`, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_saturating_sub` in the object of every fork, with `_` before it on macOS; `lantern_saturating_sub` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `a`, `b`, `out`.

### Reference

- `lean/Reference/LanternReference/SaturatingSub.lean`: `Lantern.Reference.SaturatingSub.spec` backed by `ImportedEthLib` (`EthLib.Base.Uint64.saturatingSub`), with `Lantern.Reference.SaturatingSub.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_saturating_sub.Equal`): `Lantern.X86_64.lantern_saturating_sub.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 7`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_saturating_sub.Equal`): `Lantern.ARM64.lantern_saturating_sub.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 7`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_saturating_sub.Equal`): `Lantern.RISCV64.lantern_saturating_sub.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 8`, `stackBound = 0`).

## Function `lantern_is_active_validator`

activation_epoch <= epoch < exit_epoch.

### Signature

```
lantern_is_active_validator(validator, epoch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `validator` | input | `Validator` |
| `epoch` | input | u64 |
| `out` | output | Boolean |

### Returns

- `LANTERN_OK`, always.

### Caller must

- Pass a readable, 8-byte aligned, non-wrapping 128-byte `Validator` pointer for `validator` (`Fits validator 128`), a readable, 8-byte aligned, non-wrapping 8-byte `Uint64` pointer for `epoch` (`Fits epoch 8`), and a writable, 8-byte aligned, non-wrapping 8-byte `Boolean` pointer for `out` (`Fits out 8`), with `out` disjoint from `validator` (`Apart out 8 validator 128`) and `epoch` (`Apart out 8 epoch 8`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Reads `validator.activation_epoch` (`validator + 104`), `validator.exit_epoch` (`validator + 112`), and `*epoch`, writes `1` if `activation_epoch <= *epoch < exit_epoch` (`EthLib.Consensus.isActiveValidator`) and `0` otherwise as an 8-byte little-endian `u64` to `out`, leaves all other memory unchanged, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_is_active_validator` in the object of every fork, with `_` before it on macOS; `lantern_is_active_validator` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `validator`, `epoch`, `out`.

### Reference

- `lean/Reference/LanternReference/IsActiveValidator.lean`: `Lantern.Reference.IsActiveValidator.spec` backed by `ImportedEthLib` (`EthLib.Consensus.isActiveValidator`), with `Lantern.Reference.IsActiveValidator.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_is_active_validator.Equal`): `Lantern.X86_64.lantern_is_active_validator.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 9`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_is_active_validator.Equal`): `Lantern.ARM64.lantern_is_active_validator.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 9`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_is_active_validator.Equal`): `Lantern.RISCV64.lantern_is_active_validator.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 9`, `stackBound = 0`).

## Function `lantern_is_eligible_for_activation_queue`

activation_eligibility_epoch is FAR_FUTURE_EPOCH and effective_balance is at least MIN_ACTIVATION_BALANCE.

### Signature

```
lantern_is_eligible_for_activation_queue(validator, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `validator` | input | `Validator` |
| `out` | output | Boolean |

### Returns

- `LANTERN_OK`, always.

### Caller must

- Pass a readable, 8-byte aligned, non-wrapping 128-byte `Validator` pointer for `validator` (`Fits validator 128`), and a writable, 8-byte aligned, non-wrapping 8-byte `Boolean` pointer for `out` (`Fits out 8`), with `out` disjoint from `validator` (`Apart out 8 validator 128`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Reads `validator.activation_eligibility_epoch` (`validator + 96`) and `validator.effective_balance` (`validator + 80`); before Electra writes `1` iff `activation_eligibility_epoch == FAR_FUTURE_EPOCH` and `effective_balance == MAX_EFFECTIVE_BALANCE` (`32000000000`), and at Electra and later writes `1` iff `activation_eligibility_epoch == FAR_FUTURE_EPOCH` and `effective_balance >= MIN_ACTIVATION_BALANCE` (`32000000000`) (`EthLib.Consensus.isEligibleForActivationQueue`), writing `0` otherwise as an 8-byte little-endian `u64` to `out`, leaves all other memory unchanged, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_is_eligible_for_activation_queue` in the object of every fork, with `_` before it on macOS; `lantern_is_eligible_for_activation_queue` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `validator`, `out`.

### Reference

- `lean/Reference/LanternReference/IsEligibleForActivationQueue.lean`: `Lantern.Reference.IsEligibleForActivationQueue.spec` backed by `ImportedEthLib` (`EthLib.Consensus.isEligibleForActivationQueue`), with `Lantern.Reference.IsEligibleForActivationQueue.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_is_eligible_for_activation_queue.Equal`): `Lantern.X86_64.lantern_is_eligible_for_activation_queue.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 10`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_is_eligible_for_activation_queue.Equal`): `Lantern.ARM64.lantern_is_eligible_for_activation_queue.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 11`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_is_eligible_for_activation_queue.Equal`): `Lantern.RISCV64.lantern_is_eligible_for_activation_queue.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 13`, `stackBound = 0`).

## Function `lantern_is_eligible_for_activation`

activation_eligibility_epoch is at most the finalized epoch and activation_epoch is FAR_FUTURE_EPOCH.

### Signature

```
lantern_is_eligible_for_activation(state, validator, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `validator` | input | `Validator` |
| `out` | output | Boolean |

### Returns

- `LANTERN_OK`, always.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range; pass a readable, 8-byte aligned, non-wrapping `BeaconState` pointer for `state` (`Fits state (beaconStateMinBytes preset)` where `beaconStateMinBytes` is `0x2901e8` for `mainnet` and `0x1be8` for `minimal`), a readable, 8-byte aligned, non-wrapping 128-byte `Validator` pointer for `validator` (`Fits validator 128`), and a writable, 8-byte aligned, non-wrapping 8-byte `Boolean` pointer for `out` (`Fits out 8`), with `out` disjoint from `state` (`Apart out 8 state (beaconStateMinBytes preset)`) and `validator` (`Apart out 8 validator 128`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Reads `state.finalized_checkpoint.epoch` (`state + 0x2901c0` for `mainnet`, `state + 0x1bc0` for `minimal`), `validator.activation_eligibility_epoch` (`validator + 96`), and `validator.activation_epoch` (`validator + 104`), writes `1` if `activation_eligibility_epoch <= finalized_epoch` and `activation_epoch == FAR_FUTURE_EPOCH` (`0xffffffffffffffff`, `EthLib.Consensus.Accessors.isEligibleForActivation`) and `0` otherwise as an 8-byte little-endian `u64` to `out`, leaves all other memory unchanged, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_is_eligible_for_activation` in the object of every fork, with `_` before it on macOS; `lantern_is_eligible_for_activation` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `validator`, `out`.

### Reference

- `lean/Reference/LanternReference/IsEligibleForActivation.lean`: `Lantern.Reference.IsEligibleForActivation.spec` backed by `ImportedEthLib` (`EthLib.Consensus.Accessors.isEligibleForActivation`), with `Lantern.Reference.IsEligibleForActivation.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_is_eligible_for_activation.Equal`): `Lantern.X86_64.lantern_is_eligible_for_activation.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 9`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_is_eligible_for_activation.Equal`): `Lantern.ARM64.lantern_is_eligible_for_activation.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 11`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_is_eligible_for_activation.Equal`): `Lantern.RISCV64.lantern_is_eligible_for_activation.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 13`, `stackBound = 0`).

## Function `lantern_is_slashable_validator`

Not slashed, and activation_epoch <= epoch < withdrawable_epoch.

### Signature

```
lantern_is_slashable_validator(validator, epoch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `validator` | input | `Validator` |
| `epoch` | input | u64 |
| `out` | output | Boolean |

### Returns

- `LANTERN_OK`, always.

### Caller must

- Pass a valid, readable 128-byte pointer for `validator`, a valid, readable 8-byte pointer for `epoch`, and a valid, writable 8-byte pointer for `out`, each 8-byte aligned (`validator % 8 == 0`, `epoch % 8 == 0`, `out % 8 == 0`), fitting within 64-bit address space (`Fits validator 128`, `Fits epoch 8`, `Fits out 8`), and with `validator` and `epoch` disjoint from `out` (`Apart validator 128 out 8`, `Apart epoch 8 out 8`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Reads `slashed` (1 byte at `validator + 88`), `activation_epoch` (8-byte little-endian `u64` at `validator + 104`), `withdrawable_epoch` (8-byte little-endian `u64` at `validator + 120`), and `epoch` (8-byte little-endian `u64` at `epoch`), evaluates `(slashed == 0) && (activation_epoch <= epoch < withdrawable_epoch)` (`EthLib.Consensus.isSlashableValidator`), writes `1` or `0` as an 8-byte little-endian `u64` to `out`, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_is_slashable_validator` in the object of every fork, with `_` before it on macOS; `lantern_is_slashable_validator` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `validator`, `epoch`, `out`.

### Reference

- `lean/Reference/LanternReference/IsSlashableValidator.lean`: `Lantern.Reference.IsSlashableValidator.spec` backed by `ImportedEthLib` (`EthLib.Consensus.isSlashableValidator`), with `Lantern.Reference.IsSlashableValidator.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_is_slashable_validator.Equal`): `Lantern.X86_64.lantern_is_slashable_validator.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 7 / 9 / 11` by branch, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_is_slashable_validator.Equal`): `Lantern.ARM64.lantern_is_slashable_validator.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 12`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_is_slashable_validator.Equal`): `Lantern.RISCV64.lantern_is_slashable_validator.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 11`, `stackBound = 0`).

## Function `lantern_is_compounding_withdrawal_credential`

The first byte of the credentials is COMPOUNDING_WITHDRAWAL_PREFIX.

### Signature

```
lantern_is_compounding_withdrawal_credential(withdrawal_credentials, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `withdrawal_credentials` | input | Bytes32 |
| `out` | output | Boolean |

### Returns

- `LANTERN_OK`, always.

### Caller must

- Pass a readable, 8-byte aligned, non-wrapping 32-byte `Bytes32` pointer for `withdrawal_credentials` (`Fits withdrawal_credentials 32`) and a writable, 8-byte aligned, non-wrapping 8-byte `Boolean` pointer for `out` (`Fits out 8`), with `out` byte-disjoint from `withdrawal_credentials` (`Apart out 8 withdrawal_credentials 32`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Reads byte `0` at `withdrawal_credentials`, writes `1` if `withdrawal_credentials[0] == COMPOUNDING_WITHDRAWAL_PREFIX` (`0x02`, `EthLib.Consensus.isCompoundingWithdrawalCredential`) and `0` otherwise as an 8-byte little-endian `u64` to `out`, leaves all other memory unchanged, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_is_compounding_withdrawal_credential` in the object of electra to gloas, with `_` before it on macOS; `lantern_is_compounding_withdrawal_credential` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `withdrawal_credentials`, `out`.

### Reference

- `lean/Reference/LanternReference/IsCompoundingWithdrawalCredential.lean`: `Lantern.Reference.IsCompoundingWithdrawalCredential.spec` backed by `ImportedEthLib` (`EthLib.Consensus.isCompoundingWithdrawalCredential`), with `Lantern.Reference.IsCompoundingWithdrawalCredential.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_is_compounding_withdrawal_credential.Equal`): `Lantern.X86_64.lantern_is_compounding_withdrawal_credential.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 6`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_is_compounding_withdrawal_credential.Equal`): `Lantern.ARM64.lantern_is_compounding_withdrawal_credential.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 6`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_is_compounding_withdrawal_credential.Equal`): `Lantern.RISCV64.lantern_is_compounding_withdrawal_credential.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 6`, `stackBound = 0`).

## Function `lantern_has_compounding_withdrawal_credential`

lantern_is_compounding_withdrawal_credential of the validator's credentials.

### Signature

```
lantern_has_compounding_withdrawal_credential(validator, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `validator` | input | `Validator` |
| `out` | output | Boolean |

### Returns

- `LANTERN_OK`, always.

### Caller must

- Pass a readable, 8-byte aligned, non-wrapping 128-byte `Validator` pointer for `validator` (`Fits validator 128`) and a writable, 8-byte aligned, non-wrapping 8-byte `Boolean` pointer for `out` (`Fits out 8`), with `out` byte-disjoint from `validator` (`Apart out 8 validator 128`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Calls `lantern_is_compounding_withdrawal_credential(validator + 48, out)` on the validator's `withdrawal_credentials` field, which reads byte `48` of `validator`, writes `1` if `validator.withdrawal_credentials[0] == COMPOUNDING_WITHDRAWAL_PREFIX` (`0x02`, `EthLib.Consensus.hasCompoundingWithdrawalCredential`) and `0` otherwise as an 8-byte little-endian `u64` to `out`, leaves all other non-stack memory unchanged, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 16 bytes on ARM64, 16 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_has_compounding_withdrawal_credential` in the object of electra to gloas, with `_` before it on macOS; `lantern_has_compounding_withdrawal_credential` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `validator`, `out`.

### Reference

- `lean/Reference/LanternReference/HasCompoundingWithdrawalCredential.lean`: `Lantern.Reference.HasCompoundingWithdrawalCredential.spec` backed by `ImportedEthLib` (`EthLib.Consensus.hasCompoundingWithdrawalCredential`), with `Lantern.Reference.HasCompoundingWithdrawalCredential.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_has_compounding_withdrawal_credential.Equal`): `Lantern.X86_64.lantern_has_compounding_withdrawal_credential.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 8`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_has_compounding_withdrawal_credential.Equal`): `Lantern.ARM64.lantern_has_compounding_withdrawal_credential.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 12`, `stackBound = 16`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_has_compounding_withdrawal_credential.Equal`): `Lantern.RISCV64.lantern_has_compounding_withdrawal_credential.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 14`, `stackBound = 16`).

## Function `lantern_get_max_effective_balance`

MAX_EFFECTIVE_BALANCE_ELECTRA for compounding credentials, else MIN_ACTIVATION_BALANCE.

### Signature

```
lantern_get_max_effective_balance(validator, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `validator` | input | `Validator` |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`, always.

### Caller must

- Pass a readable, 8-byte aligned, non-wrapping 128-byte `Validator` pointer for `validator` (`Fits validator 128`) and a writable, 8-byte aligned, non-wrapping 8-byte `u64` pointer for `out` (`Fits out 8`), with `out` byte-disjoint from `validator` (`Apart out 8 validator 128`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Calls `lantern_has_compounding_withdrawal_credential(validator, &tmp)` (which in turn calls `lantern_is_compounding_withdrawal_credential(validator + 48, &tmp)`), writes `MAX_EFFECTIVE_BALANCE_ELECTRA` (`2048000000000` gwei) if `validator.withdrawal_credentials[0] == COMPOUNDING_WITHDRAWAL_PREFIX` (`0x02`) and `MIN_ACTIVATION_BALANCE` (`32000000000` gwei) otherwise (`EthLib.Consensus.Credentials.getMaxEffectiveBalance`) as an 8-byte little-endian `u64` to `out`, leaves all other non-stack memory unchanged, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 32 bytes on x86-64 (return address included), 32 bytes on ARM64, 32 bytes on RISC-V; total stack across its call chain (`stackBound`): 40 bytes on x86-64, 48 bytes on ARM64, 48 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_max_effective_balance` in the object of electra to gloas, with `_` before it on macOS; `lantern_get_max_effective_balance` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `validator`, `out`.

### Reference

- `lean/Reference/LanternReference/GetMaxEffectiveBalance.lean`: `Lantern.Reference.GetMaxEffectiveBalance.spec` backed by `ImportedEthLib` (`EthLib.Consensus.Credentials.getMaxEffectiveBalance`), with `Lantern.Reference.GetMaxEffectiveBalance.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_get_max_effective_balance.Equal`): `Lantern.X86_64.lantern_get_max_effective_balance.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 21`, `stackBound = 40`).
- **ARM64** (`LanternProofs.ARM64.lantern_get_max_effective_balance.Equal`): `Lantern.ARM64.lantern_get_max_effective_balance.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 31`, `stackBound = 48`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_get_max_effective_balance.Equal`): `Lantern.RISCV64.lantern_get_max_effective_balance.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 31` if compounding else `34`, `stackBound = 48`).

## Function `lantern_compute_epoch_at_slot`

slot // SLOTS_PER_EPOCH.

### Signature

```
lantern_compute_epoch_at_slot(slot, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `slot` | input | u64 |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`, always.

### Caller must

- `slot` points to a readable 8-byte little-endian unsigned 64-bit integer (`u64`), 8-byte aligned and non-wrapping (`Fits slot 8`).
- `out` points to a writable 8-byte region, 8-byte aligned, non-wrapping (`Fits out 8`), and apart from `[slot, slot + 8)` (`Apart slot 8 out 8`).

### Function does

- Reads the 64-bit unsigned slot value at `slot`.
- Writes `slot / SLOTS_PER_EPOCH` (`32` on `mainnet`, `8` on `minimal`, matching `EthLib.Consensus.Time.computeEpochAtSlot`) as a little-endian `u64` to `out`.
- Leaves every byte outside `[out, out + 8)` unchanged and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_compute_epoch_at_slot` in the object of every fork, with `_` before it on macOS; `lantern_compute_epoch_at_slot` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `slot`, `out`.

### Reference

- `Lantern.Reference.ComputeEpochAtSlot` (`lean/Reference/LanternReference/ComputeEpochAtSlot.lean`), backed by `EthLib.Consensus.Time.computeEpochAtSlot` (`ImportedEthLib`).

### Proofs

- x86-64: `Lantern.X86_64.lantern_compute_epoch_at_slot.equal`, `publicTrace`, `nonVacuity` (`LanternProofs.X86_64.lantern_compute_epoch_at_slot.Equal`).
- ARM64: `Lantern.ARM64.lantern_compute_epoch_at_slot.equal`, `publicTrace`, `nonVacuity` (`LanternProofs.ARM64.lantern_compute_epoch_at_slot.Equal`).
- RISC-V: `Lantern.RISCV64.lantern_compute_epoch_at_slot.equal`, `publicTrace`, `nonVacuity` (`LanternProofs.RISCV64.lantern_compute_epoch_at_slot.Equal`).

## Function `lantern_compute_start_slot_at_epoch`

epoch * SLOTS_PER_EPOCH.

### Signature

```
lantern_compute_start_slot_at_epoch(epoch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `epoch` | input | u64 |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`: `out` holds the slot.
- `LANTERN_INVALID_OVERFLOW`: the slot leaves the Uint64 range.

### Caller must

- `epoch` points to a readable 8-byte little-endian unsigned 64-bit integer (`u64`), 8-byte aligned and non-wrapping (`Fits epoch 8`).
- `out` points to a writable 8-byte region, 8-byte aligned, non-wrapping (`Fits out 8`), and apart from `[epoch, epoch + 8)` (`Apart epoch 8 out 8`).

### Function does

- Reads the 64-bit unsigned epoch value at `epoch`.
- Computes `EthLib.Consensus.Time.computeStartSlotAtEpoch` (`epoch * SLOTS_PER_EPOCH`, where `SLOTS_PER_EPOCH` is `32` on `mainnet` and `8` on `minimal`): when the product fits in `u64`, writes it as a little-endian `u64` to `out` and returns `LANTERN_OK` (`0`); otherwise leaves every byte including `[out, out + 8)` unchanged and returns `LANTERN_INVALID_OVERFLOW` (`4`).
- Leaves every byte outside `[out, out + 8)` unchanged on success.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_compute_start_slot_at_epoch` in the object of every fork, with `_` before it on macOS; `lantern_compute_start_slot_at_epoch` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `epoch`, `out`.

### Reference

- `Lantern.Reference.ComputeStartSlotAtEpoch` (`lean/Reference/LanternReference/ComputeStartSlotAtEpoch.lean`), backed by `EthLib.Consensus.Time.computeStartSlotAtEpoch` (`ImportedEthLib`).

### Proofs

- x86-64: `Lantern.X86_64.lantern_compute_start_slot_at_epoch.equal`, `publicTrace`, `nonVacuity` (`LanternProofs.X86_64.lantern_compute_start_slot_at_epoch.Equal`).
- ARM64: `Lantern.ARM64.lantern_compute_start_slot_at_epoch.equal`, `publicTrace`, `nonVacuity` (`LanternProofs.ARM64.lantern_compute_start_slot_at_epoch.Equal`).
- RISC-V: `Lantern.RISCV64.lantern_compute_start_slot_at_epoch.equal`, `publicTrace`, `nonVacuity` (`LanternProofs.RISCV64.lantern_compute_start_slot_at_epoch.Equal`).

## Function `lantern_compute_activation_exit_epoch`

epoch + 1 + MAX_SEED_LOOKAHEAD.

### Signature

```
lantern_compute_activation_exit_epoch(epoch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `epoch` | input | u64 |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`: `out` holds the epoch.
- `LANTERN_INVALID_OVERFLOW`: the epoch leaves the Uint64 range.

### Caller must

- `epoch` points to a readable 8-byte little-endian unsigned 64-bit integer (`u64`), 8-byte aligned and non-wrapping (`Fits epoch 8`).
- `out` points to a writable 8-byte region, 8-byte aligned, non-wrapping (`Fits out 8`), and apart from `[epoch, epoch + 8)` (`Apart epoch 8 out 8`).

### Function does

- Reads the 64-bit unsigned epoch value at `epoch`.
- Computes `epoch + 1 + MAX_SEED_LOOKAHEAD` (`MAX_SEED_LOOKAHEAD = 4` on both `mainnet` and `minimal`, matching `EthLib.Consensus.Time.computeActivationExitEpoch`).
- If `epoch + 5 < 2^64`, writes `epoch + 5` as a little-endian `u64` to `out`, leaves every byte outside `[out, out + 8)` unchanged, and returns `LANTERN_OK` (`0`).
- If `epoch + 5 >= 2^64`, leaves every byte in memory unchanged and returns `LANTERN_INVALID_OVERFLOW` (`4`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_compute_activation_exit_epoch` in the object of every fork, with `_` before it on macOS; `lantern_compute_activation_exit_epoch` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `epoch`, `out`.

### Reference

- `Lantern.Reference.ComputeActivationExitEpoch` (`lean/Reference/LanternReference/ComputeActivationExitEpoch.lean`), backed by `EthLib.Consensus.Time.computeActivationExitEpoch` (`ImportedEthLib`).

### Proofs

- x86-64: `Lantern.X86_64.lantern_compute_activation_exit_epoch.equal`, `publicTrace`, `nonVacuity` (`LanternProofs.X86_64.lantern_compute_activation_exit_epoch.Equal`).
- ARM64: `Lantern.ARM64.lantern_compute_activation_exit_epoch.equal`, `publicTrace`, `nonVacuity` (`LanternProofs.ARM64.lantern_compute_activation_exit_epoch.Equal`).
- RISC-V: `Lantern.RISCV64.lantern_compute_activation_exit_epoch.equal`, `publicTrace`, `nonVacuity` (`LanternProofs.RISCV64.lantern_compute_activation_exit_epoch.Equal`).

## Function `lantern_is_valid_merkle_branch`

Whether the leaf, hashed up with the branch for depth levels by the bits of index, gives the root.

### Signature

```
lantern_is_valid_merkle_branch(leaf, branch, depth, index, root, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `leaf` | input | Bytes32 |
| `branch` | input | depth Bytes32 values |
| `depth` | input | u64 |
| `index` | input | u64 |
| `root` | input | Bytes32 |
| `out` | output | u64: 1 when valid, else 0 |

### Returns

- `LANTERN_OK`, always.

### Caller must

- Supply eight-byte-aligned pointers and an independently accessible branch of at least 32 times the depth in bytes.
- Keep the output word separate from every input.

### Function does

- Hash one pair per sibling using `lantern_sr_hash`. The low index bit selects the child order, then the index shifts right by one bit. Levels above 63 use a zero bit.
- Compare all 32 bytes with the supplied root. At depth zero the comparison uses the leaf directly.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 224 bytes on x86-64 (return address included), 224 bytes on ARM64, 224 bytes on RISC-V.
- With all callees, stack use is bounded by 752 bytes on x86-64, 656 bytes on ARM64 and 720 bytes on RISC-V.
- Depth and index are public. The trace is independent of all other input bytes.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_is_valid_merkle_branch` in the object of every fork, with `_` before it on macOS; `lantern_is_valid_merkle_branch` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `leaf`, `branch`, `depth`, `index`, `root`, `out`.

## Function `lantern_get_current_epoch`

The epoch of state.slot.

### Signature

```
lantern_get_current_epoch(state, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`, always.

### Caller must

- Pass a readable, 8-byte aligned, non-wrapping `BeaconState` pointer for `state` (`Fits state (beaconStateMinBytes preset)`: `0x2901e8` bytes on `mainnet`, `0x1be8` bytes on `minimal`, `a.state % 8 = 0`) and a writable, 8-byte aligned, non-wrapping 8-byte `u64` pointer for `out` (`Fits out 8`, `a.out % 8 = 0`), with `out` byte-disjoint from `state` (`Apart out 8 state (beaconStateMinBytes preset)`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Calls `lantern_compute_epoch_at_slot(state + 0x30, out)` on `state.slot` (offset `0x30` in `BeaconState`), which reads the 8-byte little-endian `u64` `state.slot`, writes `EthLib.Consensus.getCurrentEpoch state` (`state.slot >>> log2SlotsPerEpoch preset`: `>>> 5` on `mainnet`, `>>> 3` on `minimal`) as an 8-byte little-endian `u64` to `out`, leaves all other non-stack memory unchanged, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 16 bytes on ARM64, 16 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_current_epoch` in the object of every fork, with `_` before it on macOS; `lantern_get_current_epoch` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `out`.

### Reference

- `lean/Reference/LanternReference/GetCurrentEpoch.lean`: `Lantern.Reference.GetCurrentEpoch.spec` backed by `ImportedEthLib` (`EthLib.Consensus.getCurrentEpoch`), with `Lantern.Reference.GetCurrentEpoch.capacity` (`CapacityRulesOutTooSmall`) and `callees := ["lantern_compute_epoch_at_slot"]`.

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_get_current_epoch.Equal`): `Lantern.X86_64.lantern_get_current_epoch.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 7`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_get_current_epoch.Equal`): `Lantern.ARM64.lantern_get_current_epoch.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 11`, `stackBound = 16`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_get_current_epoch.Equal`): `Lantern.RISCV64.lantern_get_current_epoch.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 13`, `stackBound = 16`).

## Function `lantern_get_previous_epoch`

The current epoch minus 1, or 0 in epoch 0.

### Signature

```
lantern_get_previous_epoch(state, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`, always.

### Caller must

- Pass a readable, 8-byte aligned, non-wrapping `BeaconState` pointer for `state` (`Fits state (beaconStateMinBytes preset)`: `0x2901e8` bytes on `mainnet`, `0x1be8` bytes on `minimal`, `a.state % 8 = 0`) and a writable, 8-byte aligned, non-wrapping 8-byte `u64` pointer for `out` (`Fits out 8`, `a.out % 8 = 0`), with `out` byte-disjoint from `state` (`Apart out 8 state (beaconStateMinBytes preset)`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Calls `lantern_get_current_epoch(state, tmp1)` to obtain `epoch` (`state.slot >>> log2SlotsPerEpoch preset`: `>>> 5` on `mainnet`, `>>> 3` on `minimal`), stores `1` in `tmp2`, and calls `lantern_saturating_sub(tmp1, tmp2, out)`, which writes `EthLib.Consensus.getPreviousEpoch state` (`max(epoch - 1, 0)`) as an 8-byte little-endian `u64` to `out`, leaves all other non-stack memory unchanged, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 48 bytes on x86-64 (return address included), 48 bytes on ARM64, 48 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_previous_epoch` in the object of every fork, with `_` before it on macOS; `lantern_get_previous_epoch` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `out`.

### Reference

- `lean/Reference/LanternReference/GetPreviousEpoch.lean`: `Lantern.Reference.GetPreviousEpoch.spec` backed by `ImportedEthLib` (`EthLib.Consensus.getPreviousEpoch`), with `Lantern.Reference.GetPreviousEpoch.capacity` (`CapacityRulesOutTooSmall`) and `callees := ["lantern_get_current_epoch", "lantern_saturating_sub", "lantern_compute_epoch_at_slot"]`.

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_get_previous_epoch.Equal`): `Lantern.X86_64.lantern_get_previous_epoch.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 25`, `stackBound = 56`).
- **ARM64** (`LanternProofs.ARM64.lantern_get_previous_epoch.Equal`): `Lantern.ARM64.lantern_get_previous_epoch.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 31`, `stackBound = 64`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_get_previous_epoch.Equal`): `Lantern.RISCV64.lantern_get_previous_epoch.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 37`, `stackBound = 64`).

## Function `lantern_get_block_root_at_slot`

state.block_roots[slot % SLOTS_PER_HISTORICAL_ROOT], for a slot in the recent window.

### Signature

```
lantern_get_block_root_at_slot(state, slot, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `slot` | input | u64 |
| `out` | output | Bytes32 |

### Returns

- `LANTERN_OK`: `out` holds the root.
- `LANTERN_INVALID_BLOCK_ROOT_SLOT`: the check slot < state.slot <= slot + SLOTS_PER_HISTORICAL_ROOT failed; `out` is unwritten.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range; pass a readable, 8-byte aligned, non-wrapping `BeaconState` pointer for `state` (`Fits state (beaconStateMinBytes preset)` where `beaconStateMinBytes` is `0x2901e8` for `mainnet` and `0x1be8` for `minimal`), a readable, 8-byte aligned, non-wrapping 8-byte `u64` pointer for `slot` (`Fits slot 8`), and a writable, 8-byte aligned, non-wrapping 32-byte `Bytes32` pointer for `out` (`Fits out 32`), with `out` disjoint from `state` (`Apart out 32 state (beaconStateMinBytes preset)`) and `slot` (`Apart out 32 slot 8`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Reads the 8-byte little-endian `u64` `slot` and `state.slot` (`u64` at `state + 0x30`). If `!(slot < state.slot)` or `SLOTS_PER_HISTORICAL_ROOT < state.slot - slot` (`SLOTS_PER_HISTORICAL_ROOT` is `8192` for `mainnet` and `64` for `minimal`), leaves `out` and all other memory unchanged and returns `LANTERN_INVALID_BLOCK_ROOT_SLOT` (`2`).
- Otherwise, indexes `state.block_roots[slot % SLOTS_PER_HISTORICAL_ROOT]` (starting at `state + 0xb8`), copies the 32-byte `Bytes32` entry (`EthLib.Consensus.Accessors.getBlockRootAtSlot`) to `out`, leaves all other memory unchanged, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_block_root_at_slot` in the object of every fork, with `_` before it on macOS; `lantern_get_block_root_at_slot` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `slot`, `out`.

### Reference

- `lean/Reference/LanternReference/GetBlockRootAtSlot.lean`: `Lantern.Reference.GetBlockRootAtSlot.spec` backed by `ImportedEthLib` (`EthLib.Consensus.Accessors.getBlockRootAtSlot`), with `Lantern.Reference.GetBlockRootAtSlot.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_get_block_root_at_slot.Equal`): `Lantern.X86_64.lantern_get_block_root_at_slot.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 17`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_get_block_root_at_slot.Equal`): `Lantern.ARM64.lantern_get_block_root_at_slot.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 16`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_get_block_root_at_slot.Equal`): `Lantern.RISCV64.lantern_get_block_root_at_slot.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 22` mainnet / `21` minimal, `stackBound = 0`).

## Function `lantern_get_block_root`

lantern_get_block_root_at_slot at the start slot of epoch.

### Signature

```
lantern_get_block_root(state, epoch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `epoch` | input | u64 |
| `out` | output | Bytes32 |

### Returns

- `LANTERN_OK`: `out` holds the root.
- `LANTERN_INVALID_BLOCK_ROOT_SLOT`: the check of lantern_get_block_root_at_slot failed (`!(start_slot < state.slot)` or `SLOTS_PER_HISTORICAL_ROOT < state.slot - start_slot`); `out` is unwritten.
- `LANTERN_INVALID_OVERFLOW`: `epoch * SLOTS_PER_EPOCH` overflows `u64`; `out` is unwritten.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range; pass a readable, 8-byte aligned, non-wrapping `BeaconState` pointer for `state` (`Fits state (beaconStateMinBytes preset)` where `beaconStateMinBytes` is `0x2901e8` for `mainnet` and `0x1be8` for `minimal`), a readable, 8-byte aligned, non-wrapping 8-byte `u64` pointer for `epoch` (`Fits epoch 8`), and a writable, 8-byte aligned, non-wrapping 32-byte `Bytes32` pointer for `out` (`Fits out 32`), with `out` disjoint from `state` (`Apart out 32 state (beaconStateMinBytes preset)`) and `epoch` (`Apart out 32 epoch 8`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Calls `lantern_compute_start_slot_at_epoch(epoch, &slot)` using an 8-byte aligned stack scratch slot for `slot`. If `lantern_compute_start_slot_at_epoch` returns `LANTERN_INVALID_OVERFLOW` (`4`), leaves `out` and all other non-stack memory unchanged and returns `LANTERN_INVALID_OVERFLOW` (`4`).
- Otherwise calls `lantern_get_block_root_at_slot(state, &slot, out)`, returning its status (`LANTERN_OK` (`0`) after writing `EthLib.Consensus.Accessors.getBlockRoot` / `state.block_roots[start_slot % SLOTS_PER_HISTORICAL_ROOT]` to `out`, or `LANTERN_INVALID_BLOCK_ROOT_SLOT` (`2`) with `out` unchanged) and leaving all other non-stack memory unchanged.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 48 bytes on x86-64 (return address included), 48 bytes on ARM64, 48 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_block_root` in the object of every fork, with `_` before it on macOS; `lantern_get_block_root` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `epoch`, `out`.

### Reference

- `lean/Reference/LanternReference/GetBlockRoot.lean`: `Lantern.Reference.GetBlockRoot.spec` backed by `ImportedEthLib` (`EthLib.Consensus.Accessors.getBlockRoot`), with `Lantern.Reference.GetBlockRoot.capacity` (`CapacityRulesOutTooSmall`) and `callees := ["lantern_compute_start_slot_at_epoch", "lantern_get_block_root_at_slot"]`.

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_get_block_root.Equal`): `Lantern.X86_64.lantern_get_block_root.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 16 / 28 / 32 / 39`, `stackBound = 56`: `48` own + `8` callee).
- **ARM64** (`LanternProofs.ARM64.lantern_get_block_root.Equal`): `Lantern.ARM64.lantern_get_block_root.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 14 / 25 / 28 / 35`, `stackBound = 48`: `48` own + `0` callee).
- **RISC-V** (`LanternProofs.RISCV64.lantern_get_block_root.Equal`): `Lantern.RISCV64.lantern_get_block_root.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 46` mainnet / `45` minimal, `stackBound = 48`: `48` own + `0` callee).

## Function `lantern_get_randao_mix`

state.randao_mixes[epoch % EPOCHS_PER_HISTORICAL_VECTOR].

### Signature

```
lantern_get_randao_mix(state, epoch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `epoch` | input | u64 |
| `out` | output | Bytes32 |

### Returns

- `LANTERN_OK`, always.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range; pass a readable, 8-byte aligned, non-wrapping `BeaconState` pointer for `state` (`Fits state (beaconStateMinBytes preset)` where `beaconStateMinBytes` is `0x180148` for `mainnet` and `0x11be8` for `minimal`), a readable, 8-byte aligned, non-wrapping 8-byte `u64` pointer for `epoch` (`Fits epoch 8`), and a writable, 8-byte aligned, non-wrapping 32-byte `Bytes32` pointer for `out` (`Fits out 32`), with `out` disjoint from `state` (`Apart out 32 state (beaconStateMinBytes preset)`) and `epoch` (`Apart out 32 epoch 8`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Reads the 8-byte little-endian `u64` `epoch`, indexes `state.randao_mixes[epoch % EPOCHS_PER_HISTORICAL_VECTOR]` (`65536` entries at `state + 0x80148` for `mainnet`, `64` entries at `state + 0x1148` for `minimal`), copies the 32-byte `Bytes32` entry (`EthLib.Consensus.getRandaoMix`) to `out`, leaves all other memory unchanged, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_randao_mix` in the object of every fork, with `_` before it on macOS; `lantern_get_randao_mix` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `epoch`, `out`.

### Reference

- `lean/Reference/LanternReference/GetRandaoMix.lean`: `Lantern.Reference.GetRandaoMix.spec` backed by `ImportedEthLib` (`EthLib.Consensus.getRandaoMix`), with `Lantern.Reference.GetRandaoMix.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_get_randao_mix.Equal`): `Lantern.X86_64.lantern_get_randao_mix.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 10`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_get_randao_mix.Equal`): `Lantern.ARM64.lantern_get_randao_mix.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 12` for `mainnet`, `11` for `minimal`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_get_randao_mix.Equal`): `Lantern.RISCV64.lantern_get_randao_mix.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 19` for `mainnet`, `18` for `minimal`, `stackBound = 0`).

## Function `lantern_get_active_validator_indices`

The indices of validators active in the given epoch, in ascending order.

### Signature

```
lantern_get_active_validator_indices(state, epoch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `epoch` | input | u64 |
| `out` | output | `IndexList` |

### Returns

- `LANTERN_OK` when `out` holds the indices.
- `LANTERN_BUFFER_TOO_SMALL` when the output extent is less than `24 + 8 * state.validators.count` bytes.

### Caller must

- Pass a readable, 8-byte aligned `BeaconState` of the selected fork and preset with every `PartRef` in range. Its size field must describe the independently established readable extent. The fixed part and contiguous array of 128-byte validators must fit in that extent without address wraparound.
- Pass a readable, 8-byte aligned `epoch` buffer of 8 bytes that fits without address wraparound.
- Pass an 8-byte aligned, writable `out` buffer that fits without address wraparound and is disjoint from the input buffers and code. Initialize its 8-byte size field to the independently established accessible extent. An extent of at least 8 bytes permits the call, and an extent of at least `24 + 8 * state.validators.count` bytes guarantees success.
- Establish the core ABI entry conditions for the target, including stack alignment, a disjoint committed stack, and a direct binding to the loaded `lantern_is_active_validator` implementation for the selected fork and preset.
- Keep borrowed inputs stable and give the call exclusive access to its output and stack until it returns. Concurrent calls may share read-only inputs and must have separate outputs and stacks.
- Treat pointer values, output capacity, registry layout and count, requested epoch, and validator activation and exit epochs as public when preparing, timing and consuming the call. Publish only the encoded result fields.

### Function does

- Tests each validator in registry order on success. A validator is active when `activation_epoch <= epoch < exit_epoch`.
- Writes the offset `24`, the active count, and one little-endian u64 index per active validator. The size field and unused output bytes retain their entry values.
- Returns `LANTERN_BUFFER_TOO_SMALL` before writing any output when the accessible extent is insufficient.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack including callees is at most 120 bytes on x86-64, including return addresses, and 112 bytes on ARM64 and RISC-V.
- For `n = state.validators.count`, the modeled instruction bounds including callees are `36 + 22*n` on x86-64, `40 + 21*n` on ARM64, and `51 + 23*n` on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_active_validator_indices` in each fork object, with an underscore prefix on macOS. The internal symbol is `lantern_get_active_validator_indices`.
- Convention: The core ABI for each ISA (ARCHITECTURE.md section 6). The arguments are pointers and the epoch pointer points to a u64.
- Argument order: `state`, `epoch`, `out`.

### Reference

- The local reference decodes the validator registry and epoch and uses the pinned EthLib accessor. [Lean reference](../../lean/Reference/LanternReference/GetActiveValidatorIndices.lean), [EthLib accessor](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Accessors.lean#L117)

### Proofs

- x86-64 `Lantern.X86_64.lantern_get_active_validator_indices.equal`, `publicTrace`, `nonVacuity`. [Expected statements](../../tests/runner/lean/Registered/X86_64/lantern_get_active_validator_indices/Statement.lean)
- ARM64 `Lantern.ARM64.lantern_get_active_validator_indices.equal`, `publicTrace`, `nonVacuity`. [Expected statements](../../tests/runner/lean/Registered/ARM64/lantern_get_active_validator_indices/Statement.lean)
- RISC-V `Lantern.RISCV64.lantern_get_active_validator_indices.equal`, `publicTrace`, `nonVacuity`. [Expected statements](../../tests/runner/lean/Registered/RISCV64/lantern_get_active_validator_indices/Statement.lean)

The trace proofs cover modeled branches, calls, memory accesses and instruction counts. The RISC-V proof uses the scalar Sail board profile, with the caller, callee, and accessed data and stack in the modeled RAM window. The linked artifacts establish the code bytes and direct-call targets. The default RISC-V Linux application links text below the Sail RAM window. The focused RISC-V test executable places its code, data, and stack in that window. Complete runtime memory placement comes from the caller and execution environment.

### Test vectors

- The focused vectors cover both presets and all eight fork objects. They exercise activation and exit boundaries, unsigned epochs, empty and mixed registries, exact and short capacities, and preservation of inputs and unused output storage. The C fixture builds its state from the fork descriptor and checks the return status, preserved ABI state and stack bound.
- Generate the table with `lake env lean --run tests/generator/active_validator_indices.lean VECTOR_DIR/active_validator_indices_vectors.h`. Run `tests/runner/active_validator_indices.sh VECTOR_DIR TARGET ...` with the platform archives built. Run `python3 -I tests/runner/check_active_validator_indices_link.py VECTOR_DIR TARGET ...` to check the executable entry and callee bytes at their linked addresses. Add `--production TARGET=DIRECTORY` to check the platform's application binaries as well. The checker trusts `llvm-nm` symbol extraction and its ELF, PE and Mach-O load mapping. The loader must map the recorded bytes and preserve the checked direct-call binding.
- [Vector generator](../../tests/generator/active_validator_indices.lean), [ABI fixture](../../tests/runner/active_validator_indices.c), [Linked image checker](../../tests/runner/check_active_validator_indices_link.py)

## Function `lantern_get_total_balance`

The sum of the effective balances of indices, and at least EFFECTIVE_BALANCE_INCREMENT.

### Signature

```
lantern_get_total_balance(state, indices, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `indices` | input | `IndexList` |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`, always.

### Caller must

- `state` is an 8-byte aligned (`state % 8 == 0`), non-wrapping `BeaconState` buffer covering its fixed part (`Fits state (beaconStateMinBytes preset)`, `0x2901e8` for `mainnet` and `0x1be8` for `minimal`).
- `state.validators` `PartRef` (at `state + validatorsOffset preset`, `0x80128` for `mainnet` and `0x1128` for `minimal`) points to an 8-byte aligned (`validatorsPartOffset % 8 == 0`), non-wrapping `Validator` array (`128` bytes per entry, `effective_balance` at offset `80`) after the fixed part (`beaconStateMinBytes preset <= validatorsPartOffset`, `Fits (state + validatorsPartOffset) (128 * validatorsCount)`).
- Pass a readable, 8-byte aligned (`indices % 8 == 0`), non-wrapping `IndexList` buffer (`Fits indices (24 + 8 * indicesCount)` with `IndexList.count` at offset `16` and entries at offset `24 + 8 * k`).
- Every index in `indices` is strictly below `state.validators.count` (`indexAt k < validatorsCount`), and all entries in `indices` are distinct (`k1 != k2 -> indexAt k1 != indexAt k2`).
- The sum of the referenced validators' `effective_balance` fits in `u64` (`sumBalances < 2^64`).
- Pass a writable, 8-byte aligned (`out % 8 == 0`), non-wrapping 8-byte `u64` output buffer (`Fits out 8`) that is byte-disjoint from `state`'s fixed part, `state.validators` array, and `indices`.
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, readable inputs, and writable `out` regions.

### Function does

- Reads `state.validators.count`, `state.validators.offset`, and `indices.count`, sums `state.validators[indices[k]].effective_balance` for `0 <= k < indices.count`, clamps the sum from below to `EFFECTIVE_BALANCE_INCREMENT` (`1000000000`, matching `EthLib.Consensus.Accessors.getTotalBalance`), writes the resulting 8-byte little-endian `u64` to `*out`, leaves all other memory unchanged, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_total_balance` in the object of every fork, with `_` before it on macOS; `lantern_get_total_balance` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `indices`, `out`.

### Reference

- `Lantern.Reference.GetTotalBalance` (`lean/Reference/LanternReference/GetTotalBalance.lean`), backed by `EthLib.Consensus.Accessors.getTotalBalance` (`ImportedEthLib`).

### Proofs

- x86-64: `Lantern.X86_64.lantern_get_total_balance.equal`, `publicTrace`, `nonVacuity` (`LanternProofs.X86_64.lantern_get_total_balance.Equal`).
- ARM64: `Lantern.ARM64.lantern_get_total_balance.equal`, `publicTrace`, `nonVacuity` (`LanternProofs.ARM64.lantern_get_total_balance.Equal`).
- RISC-V: `Lantern.RISCV64.lantern_get_total_balance.equal`, `publicTrace`, `nonVacuity` (`LanternProofs.RISCV64.lantern_get_total_balance.Equal`).

## Function `lantern_get_total_active_balance`

Returns the total effective balance of validators active in the current epoch.

### Signature

```
lantern_get_total_active_balance(state, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `scratch` | scratch | `Scratch` |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`: `out` holds the total.
- `LANTERN_BUFFER_TOO_SMALL` (`1`) if the scratch span is smaller than `32 + 8 * state.validators.count`.
- `LANTERN_INVALID_OVERFLOW` (`4`) if the mathematical total exceeds the largest `u64` and the scratch span has sufficient capacity.

### Caller must

- Supply an 8-byte aligned, well-formed `BeaconState` for the linked fork and preset. Its size header equals the independently established readable extent, which fits without wrapping. The slot is at offset `0x30`.
- Keep each state part in its declared extent. The `validators` PartRef starts at `0x80128` for mainnet or `0x1128` for minimal, and its 8-byte aligned entries fit before the following `balances` part. The count respects `VALIDATOR_REGISTRY_LIMIT`. Each entry occupies 128 bytes, with `effective_balance` at 80, `activation_epoch` at 104, and `exit_epoch` at 112.
- Supply an 8-byte aligned `Scratch` buffer whose size header equals its independently established accessible extent. The extent covers the 8-byte header and fits without wrapping.
- Supply a writable 8-byte aligned, non-wrapping `u64` output span. The complete state, scratch and output spans are pairwise disjoint.
- Keep the complete writable argument spans separate from code, constants and callee stack, and keep the input separate from the callee stack. The caller reserves the documented stack bound and maintains the core ABI and platform memory permissions through return.
- Keep the borrowed buffers valid and prevent concurrent mutation of the input or conflicting access to the output or scratch throughout the call. Concurrent invocations may share read-only state.
- Treat the preset, pointer and stack geometry, scratch capacity, validator-list metadata, slot, activation/exit epochs and effective balances as public. The architectural branches, accessed fields, status, and balance may disclose these inputs. The external caller controls preparation, invocation timing and how the result is used.

### Function does

- Reads the current epoch through `lantern_get_current_epoch` and `lantern_compute_epoch_at_slot`.
- Returns `LANTERN_BUFFER_TOO_SMALL` when the complete index list would exceed scratch space after its size field. This capacity check precedes the balance scan.
- Sums the effective balance of each validator for which `activation_epoch ≤ current_epoch < exit_epoch`. If an addition overflows, returns `LANTERN_INVALID_OVERFLOW`.
- On success, writes the larger of the sum and `EFFECTIVE_BALANCE_INCREMENT` (1,000,000,000 Gwei) as an 8-byte little-endian value and returns `LANTERN_OK` (`0`).
- Preserves the full state and scratch on every return, and preserves the output on either failure. Successful output is independent of its previous bytes and scratch contents beyond the size header.

### Function never

- Makes an OS call or retains ownership of any resource.
- Retains an argument pointer or starts work that accesses an argument after return.

### Limits

- The function uses 112 stack bytes on x86-64, including the return address, 48 on ARM64, and 112 on RISC-V. The corresponding bounds including callees are 120, 64, and 128 bytes.
- For `n = state.validators.count`, the modeled instruction bounds including callees are `44 + 10*n` on x86-64, `43 + 11*n` on ARM64, and `67 + 11*n` on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_total_active_balance` in the object of every fork, with `_` before it on macOS; `lantern_get_total_active_balance` inside the object.
- Convention: the core ABI for each ISA from ARCHITECTURE.md section 6. All three arguments are pointers and the status is returned by value.
- Argument order: `state`, `scratch`, `out`.

### Reference

- [`Lantern.Reference.GetTotalActiveBalance`](../../lean/Reference/LanternReference/GetTotalActiveBalance.lean) proves the memory adapter agrees with [EthLib `getTotalActiveBalance` at `1db5572e8a2f`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Accessors.lean#L165).

### Proofs

- `equal` proves the reference result, ABI return, rollback, and memory, stack and instruction bounds. [x86-64 statement](../../tests/runner/lean/Registered/X86_64/lantern_get_total_active_balance/Statement.lean#L10), [ARM64 statement](../../tests/runner/lean/Registered/ARM64/lantern_get_total_active_balance/Statement.lean#L10), [RISC-V statement](../../tests/runner/lean/Registered/RISCV64/lantern_get_total_active_balance/Statement.lean#L10)
- `linkedPublicTrace` applies the original `publicTrace` theorem to the linked program. Read and write addresses, calls, effects and step counts agree for equal public inputs. [x86-64 statement](../../tests/runner/lean/Registered/X86_64/lantern_get_total_active_balance/Statement.lean#L13), [ARM64 statement](../../tests/runner/lean/Registered/ARM64/lantern_get_total_active_balance/Statement.lean#L13), [RISC-V statement](../../tests/runner/lean/Registered/RISCV64/lantern_get_total_active_balance/Statement.lean#L13)
- `controlTrace` proves equality of every executed instruction address, including both nested callees, when the public code placements agree. It covers short scratch, empty validator sets, all validator branches and early overflow. [x86-64 statement](../../tests/runner/lean/Registered/X86_64/lantern_get_total_active_balance/Statement.lean#L23), [ARM64 statement](../../tests/runner/lean/Registered/ARM64/lantern_get_total_active_balance/Statement.lean#L23), [RISC-V statement](../../tests/runner/lean/Registered/RISCV64/lantern_get_total_active_balance/Statement.lean#L23)
- `nonVacuity` exhibits an admissible entry with backward transfers to both callees. [x86-64 statement](../../tests/runner/lean/Registered/X86_64/lantern_get_total_active_balance/Statement.lean#L16), [ARM64 statement](../../tests/runner/lean/Registered/ARM64/lantern_get_total_active_balance/Statement.lean#L16), [RISC-V statement](../../tests/runner/lean/Registered/RISCV64/lantern_get_total_active_balance/Statement.lean#L16)
- The trusted caller establishes the ABI, buffers, ownership and stack conditions. On x86-64, memory permissions include canonical addresses across the accessible spans. The proofs use the pinned scalar ISA models. Architectural trace equality gives no physical timing bound.
- The loader preserves the validated executable bytes, permissions, relative addresses, and direct calls to the same-fork epoch helpers. The executable checks trust `llvm-nm`, the object extraction tools, and the ELF, PE, and Mach-O file-mapping parsers. The checked scalar and LX entry points use the same modeled instruction forms within this three-function chain.
- For RISC-V, text, stack and data for the invocation must fit the scalar Sail RAM window `[0x80000000, 0x100000000)`. The focused Linux executable meets this placement. The production Linux executable links below the window. Its checked relative addresses permit a uniform text mapping into the window, with an in-range stack and data supplied by the execution environment.

### Test vectors

- Pinned EthLib generates expected results for both presets and all eight fork objects. Cases cover empty and mixed registries, epoch boundaries, clamping, exact and short scratch, and the checked sum at and above the u64 limit.
- Generate the fixture with `lake env lean --run tests/generator/total_active_balance.lean VECTOR_DIR/total_active_balance_vectors.h`. Run the core ABI fixture with `tests/runner/total_active_balance.sh VECTOR_DIR TARGET ...` after building the relevant target archives.
- Run `python3 -I tests/runner/check_total_active_balance_link.py VECTOR_DIR TARGET ... --build build` to check focused and production executables. Use `--lean-certificates DIRECTORY` to replay concrete signed branch, extent and Sail-placement checks. The JSON report supplies the executable paths and byte digests for the mapped-vector runner. [Linked checker](../../tests/runner/check_total_active_balance_link.py), [Mapped-vector runner](../../tests/runner/check_total_active_balance_mapped.py)
- Native Linux x86-64, QEMU Linux ARM64 and RISC-V, and native macOS ARM64 exercise the focused executables. The Windows and macOS x86-64 focused executables are linked and their exact checked function bytes are exercised through the Linux mapper for the corresponding ISA.

## Function `lantern_increase_balance`

state.balances[index] += delta.

### Signature

```
lantern_increase_balance(state, index, delta) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `index` | input | u64 |
| `delta` | input | u64 |

### Returns

- `LANTERN_OK`, always.

### Caller must

- `state` is an 8-byte aligned (`state % 8 == 0`), non-wrapping `BeaconState` buffer covering its fixed part (`Fits state (beaconStateMinBytes preset)`, `0x2901e8` for `mainnet` and `0x1be8` for `minimal`).
- `state.balances` `PartRef` (at `state + balancesOffset preset`, `0x80138` for `mainnet` and `0x1138` for `minimal`) points to an 8-byte aligned (`balancesPartOffset % 8 == 0`), non-wrapping `u64` array after the fixed part (`beaconStateMinBytes preset <= balancesPartOffset`, `Fits (state + balancesPartOffset) (8 * balancesCount)`).
- Pass a readable, 8-byte aligned (`index % 8 == 0`), non-wrapping 8-byte `u64` pointer for `index` (`Fits index 8`) with `*index < state.balances.count`.
- Pass a readable, 8-byte aligned (`delta % 8 == 0`), non-wrapping 8-byte `u64` pointer for `delta` (`Fits delta 8`).
- `index` and `delta` are byte-disjoint from `state.balances` (`Apart (state + balancesPartOffset) (8 * balancesCount) index 8` and `Apart (state + balancesPartOffset) (8 * balancesCount) delta 8`).
- `state.balances[*index] + *delta < 2^64` (no `u64` overflow).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `state.balances[*index]` regions.

### Function does

- Reads the 8-byte little-endian `u64` `*index` and `*delta`, resolves `state.balances[*index]` via `state.balances.offset` (`balancesOffset preset`) and `state.balances.count`, adds `*delta` to `state.balances[*index]` in place (matching `EthLib.Consensus.increaseBalance`), leaves `state`'s fixed part and all other memory unchanged, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_increase_balance` in the object of every fork, with `_` before it on macOS; `lantern_increase_balance` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `index`, `delta`.

### Reference

- `Lantern.Reference.IncreaseBalance` (`lean/Reference/LanternReference/IncreaseBalance.lean`), backed by `EthLib.Consensus.increaseBalance` (`ImportedEthLib`).

### Proofs

- x86-64: `Lantern.X86_64.lantern_increase_balance.equal`, `publicTrace`, `nonVacuity` (`LanternProofs.X86_64.lantern_increase_balance.Equal`).
- ARM64: `Lantern.ARM64.lantern_increase_balance.equal`, `publicTrace`, `nonVacuity` (`LanternProofs.ARM64.lantern_increase_balance.Equal`).
- RISC-V: `Lantern.RISCV64.lantern_increase_balance.equal`, `publicTrace`, `nonVacuity` (`LanternProofs.RISCV64.lantern_increase_balance.Equal`).

## Function `lantern_decrease_balance`

state.balances[index] -= delta, down to 0.

### Signature

```
lantern_decrease_balance(state, index, delta) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState` |
| `index` | input | u64 |
| `delta` | input | u64 |

### Returns

- `LANTERN_OK`, always.

### Caller must

- `state` is an 8-byte aligned (`state % 8 == 0`), non-wrapping `BeaconState` buffer covering its fixed part (`Fits state (beaconStateMinBytes preset)`, `0x2901e8` for `mainnet` and `0x1be8` for `minimal`).
- `state.balances` `PartRef` (at `state + balancesOffset preset`, `0x80138` for `mainnet` and `0x1138` for `minimal`) points to an 8-byte aligned (`balancesPartOffset % 8 == 0`), non-wrapping `u64` array after the fixed part (`beaconStateMinBytes preset <= balancesPartOffset`, `Fits (state + balancesPartOffset) (8 * balancesCount)`).
- Pass a readable, 8-byte aligned (`index % 8 == 0`), non-wrapping 8-byte `u64` pointer for `index` (`Fits index 8`) with `*index < state.balances.count`.
- Pass a readable, 8-byte aligned (`delta % 8 == 0`), non-wrapping 8-byte `u64` pointer for `delta` (`Fits delta 8`).
- `index` and `delta` are byte-disjoint from `state.balances` (`Apart (state + balancesPartOffset) (8 * balancesCount) index 8` and `Apart (state + balancesPartOffset) (8 * balancesCount) delta 8`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI, non-overlapping code (including `lantern_saturating_sub`), stack, and writable `state.balances[*index]` regions, and callee placement for `lantern_saturating_sub`.

### Function does

- Reads the 8-byte little-endian `u64` `*index` and `*delta`, resolves `state.balances[*index]` via `state.balances.offset` (`balancesOffset preset`) and `state.balances.count`, computes saturating subtraction `state.balances[*index] - *delta` (clamped at `0`) in place via `lantern_saturating_sub` (matching `EthLib.Consensus.Mutators.decreaseBalance`), leaves `state`'s fixed part and all other memory unchanged, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 16 bytes on ARM64, 16 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_decrease_balance` in the object of every fork, with `_` before it on macOS; `lantern_decrease_balance` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `index`, `delta`.

### Reference

- `Lantern.Reference.DecreaseBalance` (`lean/Reference/LanternReference/DecreaseBalance.lean`), backed by `EthLib.Consensus.Mutators.decreaseBalance` (`ImportedEthLib`).

### Proofs

- x86-64: `Lantern.X86_64.lantern_decrease_balance.equal`, `publicTrace`, `nonVacuity` (`LanternProofs.X86_64.lantern_decrease_balance.Equal`).
- ARM64: `Lantern.ARM64.lantern_decrease_balance.equal`, `publicTrace`, `nonVacuity` (`LanternProofs.ARM64.lantern_decrease_balance.Equal`).
- RISC-V: `Lantern.RISCV64.lantern_decrease_balance.equal`, `publicTrace`, `nonVacuity` (`LanternProofs.RISCV64.lantern_decrease_balance.Equal`).

## Function `lantern_has_flag`

Bit flag_index of flags is set.

### Signature

```
lantern_has_flag(flags, flag_index, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `flags` | input | ParticipationFlags, 1 byte |
| `flag_index` | input | u64, below 8 |
| `out` | output | Boolean |

### Returns

- `LANTERN_OK`, always.

### Caller must

- Pass a readable, non-wrapping 1-byte `ParticipationFlags` pointer for `flags` (`Fits flags 1`), a readable, 8-byte aligned, non-wrapping 8-byte `Uint64` pointer for `flag_index` (`Fits flag_index 8`) with `u64At m flag_index < 8`, and a writable, 8-byte aligned, non-wrapping 8-byte `Boolean` pointer for `out` (`Fits out 8`), with `out` disjoint from `flags` (`Apart out 8 flags 1`) and `flag_index` (`Apart out 8 flag_index 8`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Reads 1 byte `*flags` and 8-byte little-endian `u64` `*flag_index`, computes `EthLib.Consensus.Participation.hasFlag (UInt8.ofNat (m flags)) (*flag_index)` (`1` if bit `*flag_index` of `*flags` is set, `0` otherwise), writes the result as an 8-byte little-endian `u64` to `out`, leaves all other memory unchanged, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_has_flag` in the object of altair to gloas, with `_` before it on macOS; `lantern_has_flag` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `flags`, `flag_index`, `out`.

### Reference

- `lean/Reference/LanternReference/HasFlag.lean`: `Lantern.Reference.HasFlag.spec` backed by `ImportedEthLib` (`EthLib.Consensus.Participation.hasFlag`), with `Lantern.Reference.HasFlag.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_has_flag.Equal`): `Lantern.X86_64.lantern_has_flag.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 7`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_has_flag.Equal`): `Lantern.ARM64.lantern_has_flag.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 7`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_has_flag.Equal`): `Lantern.RISCV64.lantern_has_flag.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 7`, `stackBound = 0`).

## Function `lantern_add_flag`

flags with bit flag_index set.

### Signature

```
lantern_add_flag(flags, flag_index, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `flags` | input | ParticipationFlags, 1 byte |
| `flag_index` | input | u64, below 8 |
| `out` | output | ParticipationFlags, 1 byte |

### Returns

- `LANTERN_OK`, always.

### Caller must

- Pass a readable, non-wrapping 1-byte `ParticipationFlags` pointer for `flags` (`Fits flags 1`), a readable, 8-byte aligned, non-wrapping 8-byte `u64` pointer for `flag_index` (`Fits flag_index 8`) holding a value below `8`, and a writable, non-wrapping 1-byte `ParticipationFlags` pointer for `out` (`Fits out 1`), with `out` byte-disjoint from both `flags` and `flag_index` (`Apart out 1 flags 1 ∧ Apart out 1 flag_index 8`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Reads the 1-byte `ParticipationFlags` at `flags` and the 64-bit `u64` `flag_index` (`< 8`) at `flag_index`, computes `EthLib.Consensus.addFlag flags flag_index` (`flags ||| (1 <<< flag_index.toUInt8)`), writes the resulting 1-byte `ParticipationFlags` to `out`, leaves all other non-stack memory unchanged, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_add_flag` in the object of altair to gloas, with `_` before it on macOS; `lantern_add_flag` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `flags`, `flag_index`, `out`.

### Reference

- `lean/Reference/LanternReference/AddFlag.lean`: `Lantern.Reference.AddFlag.spec` backed by `ImportedEthLib` (`EthLib.Consensus.addFlag`), with `Lantern.Reference.AddFlag.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_add_flag.Equal`): `Lantern.X86_64.lantern_add_flag.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 8`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_add_flag.Equal`): `Lantern.ARM64.lantern_add_flag.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 8`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_add_flag.Equal`): `Lantern.RISCV64.lantern_add_flag.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 8`, `stackBound = 0`).

## Function `lantern_get_finality_delay`

The previous epoch minus the finalized epoch.

### Signature

```
lantern_get_finality_delay(state, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`, always.

### Caller must

- Pass a readable, 8-byte aligned, non-wrapping `BeaconState` pointer for `state` (`Fits state (beaconStateMinBytes preset)`: `0x2901e8` bytes on `mainnet`, `0x1be8` bytes on `minimal`, `a.state % 8 = 0`) with `state.finalized_checkpoint.epoch ≤ get_previous_epoch(state)`, and a writable, 8-byte aligned, non-wrapping 8-byte `u64` pointer for `out` (`Fits out 8`, `a.out % 8 = 0`), with `out` byte-disjoint from `state` (`Apart out 8 state (beaconStateMinBytes preset)`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Calls `lantern_get_previous_epoch(state, tmp)` to obtain `prev_epoch`, reads `state.finalized_checkpoint.epoch` at byte offset `0x2901c0` (`mainnet`) or `0x1bc0` (`minimal`), writes `prev_epoch - state.finalized_checkpoint.epoch` (`EthLib.Consensus.Transition.EpochRewards.getFinalityDelay state`) as an 8-byte little-endian `u64` to `out`, leaves all other non-stack memory unchanged, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 48 bytes on x86-64 (return address included), 48 bytes on ARM64, 48 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_finality_delay` in the object of every fork, with `_` before it on macOS; `lantern_get_finality_delay` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `out`.

### Reference

- `lean/Reference/LanternReference/GetFinalityDelay.lean`: `Lantern.Reference.GetFinalityDelay.spec` backed by `ImportedEthLib` (`EthLib.Consensus.Transition.EpochRewards.getFinalityDelay`), with `Lantern.Reference.GetFinalityDelay.capacity` (`CapacityRulesOutTooSmall`) and `callees := ["lantern_get_previous_epoch", "lantern_get_current_epoch", "lantern_saturating_sub", "lantern_compute_epoch_at_slot"]`.

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_get_finality_delay.Equal`): `Lantern.X86_64.lantern_get_finality_delay.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 38`, `stackBound = 104`).
- **ARM64** (`LanternProofs.ARM64.lantern_get_finality_delay.Equal`): `Lantern.ARM64.lantern_get_finality_delay.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 46 / 44` for `mainnet` / `minimal`, `stackBound = 112`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_get_finality_delay.Equal`): `Lantern.RISCV64.lantern_get_finality_delay.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 57`, `stackBound = 112`).

## Function `lantern_is_in_inactivity_leak`

The finality delay is above MIN_EPOCHS_TO_INACTIVITY_PENALTY.

### Signature

```
lantern_is_in_inactivity_leak(state, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `out` | output | Boolean |

### Returns

- `LANTERN_OK`, always.

### Caller must

- Pass a readable, 8-byte aligned, non-wrapping `BeaconState` pointer for `state` (`Fits state (beaconStateMinBytes preset)`: `0x2901e8` bytes on `mainnet`, `0x1be8` bytes on `minimal`, `a.state % 8 = 0`) with `state.finalized_checkpoint.epoch ≤ get_previous_epoch(state)`, and a writable, 8-byte aligned, non-wrapping 8-byte `u64` pointer for `out` (`Fits out 8`, `a.out % 8 = 0`), with `out` byte-disjoint from `state` (`Apart out 8 state (beaconStateMinBytes preset)`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack, and writable `out` regions.

### Function does

- Calls `lantern_get_finality_delay(state, tmp)` to obtain `delay`, writes `1` if `MIN_EPOCHS_TO_INACTIVITY_PENALTY < delay` (`4 < delay`, `EthLib.Consensus.isInInactivityLeak state`) and `0` otherwise as an 8-byte little-endian `u64` to `out`, leaves all other non-stack memory unchanged, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 32 bytes on x86-64 (return address included), 32 bytes on ARM64, 32 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_is_in_inactivity_leak` in the object of every fork, with `_` before it on macOS; `lantern_is_in_inactivity_leak` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `out`.

### Reference

- `lean/Reference/LanternReference/IsInInactivityLeak.lean`: `Lantern.Reference.IsInInactivityLeak.spec` backed by `ImportedEthLib` (`EthLib.Consensus.isInInactivityLeak`), with `Lantern.Reference.IsInInactivityLeak.capacity` (`CapacityRulesOutTooSmall`) and `callees := ["lantern_get_finality_delay", "lantern_get_previous_epoch", "lantern_get_current_epoch", "lantern_saturating_sub", "lantern_compute_epoch_at_slot"]`.

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_is_in_inactivity_leak.Equal`): `Lantern.X86_64.lantern_is_in_inactivity_leak.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 50`, `stackBound = 136`).
- **ARM64** (`LanternProofs.ARM64.lantern_is_in_inactivity_leak.Equal`): `Lantern.ARM64.lantern_is_in_inactivity_leak.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 59 / 57` for `mainnet` / `minimal`, `stackBound = 144`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_is_in_inactivity_leak.Equal`): `Lantern.RISCV64.lantern_is_in_inactivity_leak.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 72`, `stackBound = 144`).

## Function `lantern_get_eligible_validator_indices`

Return indices in ascending order. A validator qualifies if active in the previous epoch or
if slashed with a withdrawable epoch strictly greater than the previous epoch plus one.
At genesis, the previous epoch is zero. The scan keeps both cursors in registers and checks
capacity for the entire registry before writing the first index.

### Signature

```
lantern_get_eligible_validator_indices(state, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `out` | output | `IndexList` |

### Returns

- `LANTERN_OK`: `out` holds the indices.
- `LANTERN_BUFFER_TOO_SMALL`: `out` has room for fewer entries than there are validators.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Pass separate eight-byte aligned buffers. Initialize the size word of `out` to its accessible capacity in bytes, at least eight.

### Function does

- For a registry of length `n`, require at least `24 + 8*n` bytes in `out`. If the capacity is smaller, return before writing anything.
- On success preserve the size, set the offset to 24, set the count to the number of eligible validators, and write their 64-bit indices starting at that offset. Leave unused capacity untouched.

### Effects

The slot, registry and output capacity are public. The state is read-only. There are no callees.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_eligible_validator_indices` in the object of every fork, with `_` before it on macOS; `lantern_get_eligible_validator_indices` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `out`.

### Reference

The [contract](../../lean/Reference/LanternReference/GetEligibleValidatorIndices.lean) and [shared proof](../../lean/Proofs/LanternProofs/GetEligibleValidatorIndices.lean) relate the stored list to [ETHLIB getEligibleValidatorIndices](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Transition/EpochRewards.lean) for any state with the input slot and registry.

### Proofs

- The expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_get_eligible_validator_indices/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_get_eligible_validator_indices/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_get_eligible_validator_indices/Statement.lean) cover both presets from Phase 0 through Gloas.
- The [linked checker](../../tests/runner/check_get_eligible_validator_indices_linked.py) verifies the bytes, call destinations, argument registers and status checks in the inactivity penalty and attestation component or flag index paths.
- The [generator](../../tests/generator/get_eligible_validator_indices.py) supplies 2,048 cases to the [ETHLIB runner](../../tests/runner/get_eligible_validator_indices_reference.sh) and [binary harness](../../tests/runner/get_eligible_validator_indices.c).

### Performance

Ten alternating pairs after warmup on AMD EPYC 4345P core 12, Linux x86-64 mainnet Gloas, measured nanoseconds per call with `CLOCK_MONOTONIC_RAW`. The mixed workload exits every second validator at the previous epoch and marks every third validator slashed with a later withdrawal epoch. Each sample checks status and the ordered result.

| Registry | Calls per sample | Previous median (range) | Leaf median (range) |
|---|---|---|---|
| Empty | 2,000,000 | 3.248 (3.236–3.269) | 0.766 (0.759–0.929) |
| 16 active | 100,000 | 21.680 (21.447–21.830) | 7.471 (7.343–7.704) |
| 1,024 active | 1,600 | 1,194.787 (1,187.261–1,200.523) | 420.058 (415.729–423.111) |
| 1,024 mixed | 1,600 | 1,288.039 (1,281.531–1,295.588) | 499.056 (472.178–501.927) |

Keeping the epoch and cursors in registers removes the previous 112-byte frame and the per-validator call. These timings apply to this CPU and workload.

## Function `lantern_get_unslashed_participating_indices`

The unslashed validators active in epoch whose participation flags for epoch have flag_index set, ascending.

### Signature

```
lantern_get_unslashed_participating_indices(state, flag_index, epoch, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `flag_index` | input | u64, below 8 |
| `epoch` | input | u64 |
| `scratch` | scratch | `Scratch` |
| `out` | output | `IndexList` |

### Returns

- `LANTERN_OK`: `out` holds the indices.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` has fewer than S(1) bytes, or `out` has room for fewer entries than there are validators.
- `LANTERN_INVALID_PARTICIPATION_EPOCH`: epoch is neither the previous nor the current epoch.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Pass eight-byte-aligned arguments. Set the scratch and output byte capacities in their first words. Keep output storage disjoint from inputs and scratch.

### Function does

- Check output capacity for a 24-byte header and one eight-byte index per validator. Require S(1) bytes of scratch, equal to 1,048,576 plus the list size. Leave scratch unchanged.
- Select the current flags if the requested epoch is current, including epoch zero at genesis. Otherwise accept only the previous epoch.
- Visit validators in ascending order. Emit an index when activation has occurred, exit has not occurred, the validator is unslashed and the requested bit is set.
- Write the data offset (24) and count in the second and third output words. Preserve the capacity word, unused entries and the whole output on error.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), zero on ARM64 and RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_unslashed_participating_indices` in the object of altair to gloas, with `_` before it on macOS; `lantern_get_unslashed_participating_indices` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `flag_index`, `epoch`, `scratch`, `out`.

## Function `lantern_get_base_reward_per_increment`

EFFECTIVE_BALANCE_INCREMENT * BASE_REWARD_FACTOR // integer_squareroot(total active balance).

### Signature

```
lantern_get_base_reward_per_increment(state, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `scratch` | scratch | `Scratch` |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`: `out` holds the reward.
- The function returns `LANTERN_BUFFER_TOO_SMALL` if `scratch` has fewer than `32 + 8 * validator_count` bytes.
- The function returns `LANTERN_INVALID_OVERFLOW` if the active balance sum exceeds the range of a u64.
- Both errors leave `out` unchanged.

### Caller must

- Use an Altair or later state and the corresponding preset.
- Supply three 8-byte aligned pointers with disjoint state, scratch and output ranges. The scratch header records its capacity. Provide eight writable bytes for the result.
- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- Read the total active balance for the current epoch, with a minimum of one effective balance increment.
- On success, divide 64,000,000,000 by the integer square root of that balance, rounding down. Write the quotient to `out`.
- Propagate a capacity or overflow error from the balance calculation before calling the square root function.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 48 bytes on x86-64 (return address included), 48 bytes on ARM64, 48 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_base_reward_per_increment` in the object of altair to gloas, with `_` before it on macOS; `lantern_get_base_reward_per_increment` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `scratch`, `out`.

### Proofs

The [reference](../../lean/Reference/LanternReference/GetBaseRewardPerIncrement.lean) uses ETHLIB to compute the total active balance and base reward per increment. The implementation calls `lantern_get_total_active_balance` with a stack destination. On success, it calls `lantern_integer_squareroot` and divides 64,000,000,000 by the positive result. The proof bounds below add to the instruction bound for total active balance.

- The [x86-64 statements](../../tests/runner/lean/Registered/X86_64/lantern_get_base_reward_per_increment/Statement.lean) and [proofs](../../lean/Proofs/LanternProofs/X86_64/lantern_get_base_reward_per_increment/Equal.lean) cover `equal`, `publicTrace`, `controlTrace` and `nonVacuity` with at most 669 additional instructions.
- The [ARM64 statements](../../tests/runner/lean/Registered/ARM64/lantern_get_base_reward_per_increment/Statement.lean) and [proofs](../../lean/Proofs/LanternProofs/ARM64/lantern_get_base_reward_per_increment/Equal.lean) cover `equal`, `publicTrace`, `controlTrace` and `nonVacuity` with at most 478 additional instructions.
- The [RISC-V statements](../../tests/runner/lean/Registered/RISCV64/lantern_get_base_reward_per_increment/Statement.lean) and [proofs](../../lean/Proofs/LanternProofs/RISCV64/lantern_get_base_reward_per_increment/Equal.lean) cover `equal`, `publicTrace`, `controlTrace` and `nonVacuity` with at most 416 additional instructions.

## Function `lantern_get_base_reward`

Computes a validator's base reward using the formula for the selected fork.

### Signature

```
lantern_get_base_reward(state, index, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `index` | input | u64 |
| `scratch` | scratch | `Scratch` |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`: `out` holds the reward.
- The function returns `LANTERN_BUFFER_TOO_SMALL` if `scratch` has fewer than `32 + 8 * validator_count` bytes.
- The function returns `LANTERN_INVALID_OVERFLOW` if the active balance sum exceeds the range of a u64.
- Both errors leave `out` unchanged.

### Caller must

- Supply four 8-byte aligned pointers. Keep the scratch and output ranges disjoint from each other and from both inputs. The scratch header records its capacity in bytes.
- For Phase 0, the selected effective balance multiplied by 64 must fit in a u64.
- Pass an index below the number of validators.
- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- Phase0: effective_balance * BASE_REWARD_FACTOR // integer_squareroot(total active balance) // BASE_REWARDS_PER_EPOCH.
- Altair and later: the effective balance increments times lantern_get_base_reward_per_increment.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- The function uses 64 bytes of stack in Phase 0 and 48 bytes in later forks, including the return address on x86-64. Including callees, the respective bounds are 184 and 216 bytes on x86-64, 128 and 160 bytes on ARM64, and 192 and 224 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_base_reward` in the object of every fork, with `_` before it on macOS; `lantern_get_base_reward` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `index`, `scratch`, `out`.

### Proofs

The [reference](../../lean/Reference/LanternReference/GetBaseReward.lean) uses ETHLIB's total active balance and base reward operations. In Phase 0 the implementation calls `lantern_get_total_active_balance` and `lantern_integer_squareroot` directly. Later forks use `lantern_get_base_reward_per_increment`. The following instruction bounds include the square root and add to the bound for total active balance.

- The [x86-64 statements](../../tests/runner/lean/Registered/X86_64/lantern_get_base_reward/Statement.lean) and [proofs](../../lean/Proofs/LanternProofs/X86_64/lantern_get_base_reward/Equal.lean) cover `equal`, `publicTrace`, `controlTrace` and `nonVacuity` with at most 1352 additional instructions.
- The [ARM64 statements](../../tests/runner/lean/Registered/ARM64/lantern_get_base_reward/Statement.lean) and [proofs](../../lean/Proofs/LanternProofs/ARM64/lantern_get_base_reward/Equal.lean) cover `equal`, `publicTrace`, `controlTrace` and `nonVacuity` with at most 972 additional instructions.
- The [RISC-V statements](../../tests/runner/lean/Registered/RISCV64/lantern_get_base_reward/Statement.lean) and [proofs](../../lean/Proofs/LanternProofs/RISCV64/lantern_get_base_reward/Equal.lean) cover `equal`, `publicTrace`, `controlTrace` and `nonVacuity` with at most 856 additional instructions.

## Function `lantern_compute_shuffled_permutation`

Compute the shuffled index for every element using ETHLIB's `computeShuffledPermutation`.

### Signature

```
lantern_compute_shuffled_permutation(index_count, seed, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `index_count` | input | pointer to a little-endian u64 |
| `seed` | input | 32 bytes |
| `scratch` | scratch | `Scratch` with a capacity header |
| `out` | output | `IndexList` with a capacity header |

### Caller must

- Pass four eight-byte-aligned pointers. Read-only inputs may overlap.
- Give each writable buffer at least eight bytes. Its first little-endian u64 holds the full capacity in bytes, including the header.
- Keep the entire scratch and output buffers separate from each other and from both inputs.

### Function does

- Return `LANTERN_INVALID_SHUFFLED_INDEX` (5) if the count exceeds 2^40.
- Otherwise return `LANTERN_BUFFER_TOO_SMALL` (1) if scratch has fewer than `8 + 32 * ceil(index_count / 256)` bytes or output has fewer than `24 + 8 * index_count` bytes. Both errors leave both buffers unchanged.
- On success, preserve both capacities. Write the byte offset 24 and count at output offsets 8 and 16, followed by the little-endian u64 indices. A zero count yields an empty list and skips hashing.
- For a nonempty list, run 90 rounds for mainnet or 10 for minimal. Compute each pivot and each 256-position bucket digest once per round with `lantern_sha256_short`. Store the bucket digests after the scratch header. Return `LANTERN_OK` (0).

### Function never

- Modifies the inputs, makes an OS call or retains pointers after returning.

### Limits

- Each ISA uses 176 stack bytes, including the x86-64 return address. Including callees, the bounds are 832 bytes on x86-64, 736 on ARM64 and 800 on RISC-V.
- The count, seed and capacities are public. Initial buffer contents beyond the headers do not affect the trace.

### ABI

- Role L1 uses the core calling convention in section 6 of ARCHITECTURE.md.
- The symbol is `lantern_<fork>_compute_shuffled_permutation` in each fork object with a leading underscore on macOS. The internal name is `lantern_compute_shuffled_permutation`.
- Pass `index_count`, `seed`, `scratch` and `out` in that order.

## Function `lantern_compute_shuffled_index`

Find the shuffled position of one index using the active preset.

### Signature

```
lantern_compute_shuffled_index(index, index_count, seed, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `index` | input | pointer to a little-endian u64 |
| `index_count` | input | pointer to a little-endian u64 |
| `seed` | input | 32 bytes |
| `scratch` | scratch | `Scratch` with an eight-byte capacity header |
| `out` | output | pointer to a little-endian u64 |

### Caller must

- Pass five eight-byte-aligned pointers. Read-only inputs may overlap.
- Give `scratch` a capacity of at least eight bytes, including the header. Store the capacity in bytes as a little-endian u64 in the header.
- Keep the full scratch buffer and the output separate from one another and from every input.

### Function does

- Return `LANTERN_INVALID_SHUFFLED_INDEX` (5) with `out` unchanged if the index is at least the count or the count exceeds 2^40.
- Otherwise apply the rounds of ETHLIB's `computeShuffledIndex` in order, 90 for mainnet and 10 for minimal. Each round calls `lantern_sha256_short` on the seed and round byte for the pivot, then on the same prefix and a four-byte little-endian bucket number for the selection bit.
- Write the final index to `out` and return `LANTERN_OK` (0).

### Function never

- Changes the input bytes or reads or writes the scratch payload.
- Makes an OS call or keeps a pointer after returning.

### Limits

- The function uses 176 bytes of stack on each ISA, including the return address on x86-64. Including callees, the bounds are 832 bytes on x86-64, 736 on ARM64 and 800 on RISC-V.
- The index, count, seed and scratch capacity are public. The trace is independent of the scratch payload.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_compute_shuffled_index` in each fork object, with a leading underscore on macOS. The internal name is `lantern_compute_shuffled_index`.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `index`, `index_count`, `seed`, `scratch`, `out`.

## Function `lantern_get_seed`

Computes SHA-256 over the domain type, the little-endian epoch, and the RANDAO mix at the preset’s lookahead index.

### Signature

```
lantern_get_seed(state, epoch, domain_type, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `epoch` | input | u64 |
| `domain_type` | input | DomainType, 4 bytes |
| `out` | output | Bytes32 |

### Returns

- `LANTERN_OK`: `out` holds the seed.
- `LANTERN_INVALID_OVERFLOW`: epoch + EPOCHS_PER_HISTORICAL_VECTOR leaves the Uint64 range.

### Caller must

- Pass an 8-byte aligned pointer to a valid `BeaconState` with every PartRef in range. The complete buffer must be readable, fit in the address space, and include the fixed prefix of `0x2901e8` bytes for mainnet or `0x1be8` bytes for minimal.
- Pass a readable, 8-byte aligned pointer to an 8-byte `epoch` and a readable, 4-byte aligned pointer to a 4-byte `domain_type`. Both regions must fit in the address space. Pass a writable, 8-byte aligned pointer to a 32-byte `out` that fits and is disjoint from the complete state buffer, the epoch, and the domain type.
- Satisfy the core ABI entry contract with stack-pointer alignment and the required stack, data, and executable memory permissions. Keep the code and stack disjoint from writable output and keep the stack disjoint from readable inputs. Total stack bounds are 736 bytes on x86-64, 640 bytes on ARM64, and 736 bytes on RISC-V, including callees.
- Keep the inputs live and stable during the call, and provide exclusive write access to the output and stack for the duration of the call.

### Function does

- Adds the preset’s history size to the little-endian epoch with Uint64 overflow checking. The history size is 65,536 for mainnet and 64 for minimal. On overflow, the function returns `LANTERN_INVALID_OVERFLOW` (`4`) and preserves all non-stack memory.
- On success, subtracts `MIN_SEED_LOOKAHEAD + 1` (2) from the checked sum and indexes `state.randao_mixes` modulo the history size. The caller builds a 44-byte stack message in the order `domain_type || uint_to_bytes8(epoch) || mix` and stores an aligned 8-byte little-endian count of 44. It calls `lantern_sha256_short` with pointers to the message, the count, and `out`. It returns `LANTERN_OK` (`0`), preserves all other non-stack memory, and restores the ABI-preserved registers.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 80 bytes on x86-64 (return address included), 80 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_seed` in the object of every fork, with `_` before it on macOS; `lantern_get_seed` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, with `epoch` pointing to a little-endian u64.
- Argument order: `state`, `epoch`, `domain_type`, `out`.

### Reference

- `Lantern.Reference.GetSeed.spec` defines the contract and `Lantern.Reference.GetSeed.capacity` discharges its capacity obligation. [Reference contract](../../lean/Reference/LanternReference/GetSeed.lean), [pinned EthLib getSeed](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Accessors.lean#L307).

### Proofs

- The architectural trace treats the arguments, BeaconState contents, epoch, domain type, and results as public. This claim covers modeled control flow and memory accesses. Physical timing, loader behavior, hardware, and the runtime validity and ownership of caller-supplied buffers remain trust assumptions.
- The registered statements specify `equal`, `publicTrace`, and `nonVacuity` for the portable scalar path and compose with the short SHA proof. [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_get_seed/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_get_seed/Statement.lean), [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_get_seed/Statement.lean).
- The linked checker uses LLVM symbol and object tools and the repository's binary parsers to verify the caller and reached callees across all seven targets. The scalar proofs assume that the loader maps the checked instructions with the executable permissions, alignment, and relative placement stated by each ISA contract. The RV64 proof uses the pinned Sail scalar RAM profile. The linked checker verifies a uniform `0x80000000` rebase of the RV64 ELF addresses into that profile's mapped RAM. Its `--lean-rv-placement` option generates Lean checks of actual call operands and modeled placement. The available accelerated x86-64 and ARM64 leaves have linked-byte and runtime vector coverage. The formal SHA leaf is scalar. [Linked checker](../../tests/runner/check_get_seed_linked.py).
- The vector generator uses the pinned EthLib accessor and exercises both uint64 overflow thresholds for each preset. It generates headers under the build directory for the ABI runner, which checks status, digest, input and output boundary preservation, stack bounds, and the preserved registers. [Vector generator](../../tests/generator/get_seed_vectors.lean), [vector runner](../../tests/runner/check_get_seed_vectors.sh).

## Function `lantern_compute_proposer_index`

The first candidate of the shuffled indices that passes the effective balance draw.

### Signature

```
lantern_compute_proposer_index(state, indices, seed, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `indices` | input | `IndexList` of validator indices |
| `seed` | input | Bytes32 |
| `scratch` | scratch | `Scratch` |
| `out` | output | u64 |

### Returns

- `LANTERN_OK`: `out` holds the proposer.
- `LANTERN_INVALID_NO_INDICES`: `indices` is empty.

### Caller must

- Pass indices below the number of validators.
- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- Before electra: draws one random byte per candidate, sha256(seed + uint_to_bytes(i // 32))[i % 32], against MAX_EFFECTIVE_BALANCE.
- Electra and later: draws a 16-bit value per candidate against MAX_EFFECTIVE_BALANCE_ELECTRA.
- Runs compute_shuffled_index of each candidate inline: the pivot of each of the `SHUFFLE_ROUND_COUNT` rounds, bytes_to_uint64(sha256(seed + round)[0:8]) % total, once for the seed, then one digest of the position's bucket a round for each candidate. The pivots depend only on the seed, the round and the total, so each candidate gets the spec's index.
- Hashes the random bytes once for each 16 candidates (32 before electra): the candidates of one i // 16 (i // 32) read the same digest, as the spec's steps do.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own with the mainnet preset: 992 bytes on x86-64 (return address included), 992 bytes on ARM64, 992 bytes on RISC-V.
- Stack of its own with the minimal preset: 992 bytes on x86-64 (return address included), 352 bytes on ARM64, 992 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_compute_proposer_index` in the object of phase0 to fulu, with `_` before it on macOS; `lantern_compute_proposer_index` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `indices`, `seed`, `scratch`, `out`.

## Function `lantern_compute_balance_weighted_selection`

size candidates drawn by effective balance, with repeats, from indices in order or shuffled.

### Signature

```
lantern_compute_balance_weighted_selection(state, indices, seed, size, shuffle_indices, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `indices` | input | `IndexList` of validator indices |
| `seed` | input | Bytes32 |
| `size` | input | u64 |
| `shuffle_indices` | input | u64: 1 or 0 |
| `scratch` | scratch | `Scratch` |
| `out` | output | `size` u64 validator indices |

### Returns

- `LANTERN_OK`: `out` holds the indices.
- `LANTERN_INVALID_NO_INDICES`: `indices` is empty.
- `LANTERN_INVALID_OVERFLOW`: an effective balance times 2^16 - 1 passes 2^64 - 1.

### Caller must

- Pass indices below the number of validators.
- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- Draws a 16-bit value for candidate i from sha256(seed + uint_to_bytes(i // 16)) against MAX_EFFECTIVE_BALANCE_ELECTRA, as the spec does.
- With `shuffle_indices` 1: compute_shuffled_index of each candidate inline, with the pivots of the `SHUFFLE_ROUND_COUNT` rounds once for the seed, as lantern_compute_proposer_index does.
- Hashes the random bytes once for each 16 candidates.
- Does not read `scratch`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own with the mainnet preset: 992 bytes on x86-64 (return address included), 992 bytes on ARM64, 992 bytes on RISC-V.
- Stack of its own with the minimal preset: 992 bytes on x86-64 (return address included), 352 bytes on ARM64, 992 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_compute_balance_weighted_selection` in the object of gloas, with `_` before it on macOS; `lantern_compute_balance_weighted_selection` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer, and numbers are u64.
- Argument order: `state`, `indices`, `seed`, `size`, `shuffle_indices`, `scratch`, `out`.

## Function `lantern_compute_proposer_indices`

For each slot of epoch, lantern_compute_proposer_index with the seed sha256(seed + uint_to_bytes(slot)); gloas: lantern_compute_balance_weighted_selection of size 1, shuffled.

### Signature

```
lantern_compute_proposer_indices(state, epoch, seed, indices, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `epoch` | input | u64 |
| `seed` | input | Bytes32 |
| `indices` | input | `IndexList` of validator indices |
| `scratch` | scratch | `Scratch` |
| `out` | output | ProposerIndices: SLOTS_PER_EPOCH u64 |

### Returns

- `LANTERN_OK`: `out` holds the proposers.
- A `LANTERN_INVALID_*` code: a check of lantern_compute_proposer_index failed, or the start slot leaves the Uint64 range.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 192 bytes on x86-64 (return address included), 192 bytes on ARM64, 192 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_compute_proposer_indices` in the object of every fork, with `_` before it on macOS; `lantern_compute_proposer_indices` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `epoch`, `seed`, `indices`, `scratch`, `out`.

## Function `lantern_get_beacon_proposer_indices`

lantern_compute_proposer_indices with the active validators and the DOMAIN_BEACON_PROPOSER seed of epoch; gloas leaves out slashed validators.

### Signature

```
lantern_get_beacon_proposer_indices(state, epoch, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `epoch` | input | u64 |
| `scratch` | scratch | `Scratch` |
| `out` | output | ProposerIndices: SLOTS_PER_EPOCH u64 |

### Returns

- `LANTERN_OK`: `out` holds the proposers.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` has fewer than S(2) bytes.
- A `LANTERN_INVALID_*` code: a check of a callee failed.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- Gloas: drops the slashed validators from the active list in place, in order, before lantern_compute_proposer_indices.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 144 bytes on ARM64, 144 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_beacon_proposer_indices` in the object of every fork, with `_` before it on macOS; `lantern_get_beacon_proposer_indices` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `epoch`, `scratch`, `out`.

## Function `lantern_compute_fork_data_root`

hash_tree_root(ForkData(current_version, genesis_validators_root)).

### Signature

```
lantern_compute_fork_data_root(current_version, genesis_validators_root, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `current_version` | input | Version, 4 bytes |
| `genesis_validators_root` | input | Bytes32 |
| `scratch` | scratch | `Scratch` |
| `out` | output | Bytes32 |

### Returns

- `LANTERN_OK`: `out` holds the root.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` has fewer than `LANTERN_SCRATCH_FIXED` bytes.

### Caller must

- Align the version and genesis root to four bytes. Align scratch and output to eight bytes.
- Supply at least the eight-byte size word at the start of scratch. Its value is the accessible size in bytes including that word.
- Keep scratch and output disjoint from one another and from both inputs.

### Function does

- Checks scratch capacity before writing anything. A short buffer leaves memory unchanged.
- Encodes the version with 28 zero bytes and copies the genesis root into the second 32-byte SSZ chunk. Scratch bytes 8 through 103 hold the 24-byte header, the two chunks and the length word.
- Transfers control to [`lantern_sr_hash`](state.md#function-lantern_sr_hash), which returns directly to the caller. The [reference proof](../../lean/Reference/LanternReference/ForkDataRoot.lean) identifies the ordered hash with ETHLIB's `computeForkDataRoot`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- The tail transfer adds no stack frame. Including SHA-256 and return addresses, stack use is at most 528 bytes on x86-64, 432 on ARM64 and 496 on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_compute_fork_data_root` in the object of every fork, with `_` before it on macOS; `lantern_compute_fork_data_root` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `current_version`, `genesis_validators_root`, `scratch`, `out`.

## Function `lantern_compute_domain`

domain_type + the first 28 bytes of the fork data root.

### Signature

```
lantern_compute_domain(domain_type, fork_version, genesis_validators_root, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `domain_type` | input | DomainType, 4 bytes |
| `fork_version` | input | Version, 4 bytes |
| `genesis_validators_root` | input | Bytes32 |
| `scratch` | scratch | `Scratch` |
| `out` | output | Bytes32 |

### Returns

- `LANTERN_OK`: `out` holds the four domain type bytes followed by the first 28 bytes of the ETHLIB ForkData root.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` has fewer than `LANTERN_SCRATCH_FIXED` bytes. Output and scratch remain unchanged.

### Caller must

- Supply the fork version and genesis root explicitly. For ETHLIB's defaults, pass the configured `GENESIS_FORK_VERSION` and a zero root.
- Align the domain type, version, root and output to four bytes. Align scratch to eight bytes and store its capacity in its first eight bytes.
- Keep scratch and output disjoint from each other and from all three inputs.

### Function does

- Compute the ForkData root in a separate stack buffer. Propagate a scratch capacity failure before writing the output.
- Copy the four domain type bytes followed by the first 28 bytes of the root to the output.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 64 bytes on ARM64, 64 bytes on RISC-V.
- Including the call to `lantern_compute_fork_data_root` and its hash implementation, peak stack use is bounded by 592 bytes on x86-64, 496 bytes on ARM64 and 560 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_compute_domain` in the object of every fork, with `_` before it on macOS; `lantern_compute_domain` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `domain_type`, `fork_version`, `genesis_validators_root`, `scratch`, `out`.

## Function `lantern_get_domain`

Use the previous fork version before the state's fork epoch and the current version at or after that epoch. Pass the selected version and the genesis validators root to `lantern_compute_domain`.

### Signature

```
lantern_get_domain(state, domain_type, epoch, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `domain_type` | input | DomainType, 4 bytes |
| `epoch` | input | u64 |
| `scratch` | scratch | `Scratch` |
| `out` | output | Bytes32 |

### Returns

- `LANTERN_OK`: `out` holds the domain.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` has fewer than `LANTERN_SCRATCH_FIXED` bytes. Output and scratch remain unchanged.

### Caller must

- Pass a pointer to the current epoch when the spec passes None.
- Align state, epoch and scratch to eight bytes and the domain type and output to four bytes. Store the scratch capacity in its first eight bytes.
- Keep scratch and output disjoint from one another and from all inputs.
- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- Read the requested epoch and the fork epoch from their respective buffers. Select the previous version for a strictly earlier request and the current version otherwise.
- Pass the domain type, selected version, genesis validators root, scratch and output to `lantern_compute_domain`. Return its status.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), zero bytes on ARM64 and RISC-V.
- The tail transfer reuses the return address. Including all callees, stack use is bounded by 592 bytes on x86-64, 496 bytes on ARM64 and 560 bytes on RISC-V.
- The requested epoch, the state's fork epoch and the scratch capacity are public for the trace proof.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_get_domain` in the object of every fork, with `_` before it on macOS; `lantern_get_domain` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `domain_type`, `epoch`, `scratch`, `out`.

## Function `lantern_compute_signing_root`

hash_tree_root(SigningData(hash_tree_root(object), domain)).

### Signature

```
lantern_compute_signing_root(type, object, domain, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `type` | input | asm-ssz `TypeDescriptor` of the object: an ABI argument for the spec's SSZ type |
| `object` | input | asm-ssz `Value` of that type |
| `domain` | input | Bytes32 |
| `scratch` | scratch | `Scratch` |
| `out` | output | Bytes32 |

### Returns

- `LANTERN_OK`: `out` holds the root.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` has fewer than `LANTERN_SCRATCH_FIXED` bytes, or fewer than the root node of `type` needs.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L1.
- Symbol: `lantern_<fork>_compute_signing_root` in the object of every fork, with `_` before it on macOS; `lantern_compute_signing_root` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `type`, `object`, `domain`, `scratch`, `out`.

## Function `lantern_sha256_short`

SHA-256 of at most 96 bytes.

### Signature

```
lantern_sha256_short(bytes, length, digest) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `bytes` | input | `n` bytes |
| `length` | input | Pointer to an aligned little-endian u64 containing `n ≤ 96` |
| `digest` | output | 32 bytes |

### Caller must

- Pass a readable, non-wrapping n-byte buffer and a readable, non-wrapping, 8-byte-aligned length slot holding n ≤ 96. Pass a writable, 8-byte-aligned, non-wrapping 32-byte digest buffer disjoint from both input regions. The two readable input regions may overlap.
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack (`656` bytes on x86-64 including `512` for `crypto_sha256`, `560` bytes on ARM64 including `416` for `crypto_sha256`, `624` bytes on RISC-V including `480` for `crypto_sha256`), both readable inputs, and writable `digest` regions.

### Function does

- Reads the length, allocates a 128-byte stack `ByteList` header + payload (`size = n + 24`, `offset = 24`, `count = n`), copies the `n` input bytes from `bytes` into the stack payload, invokes the serial `crypto_sha256` implementation through `crypto_sr_sha256` in both build profiles, writes the 32-byte SHA-256 digest ([pinned `EthLib.Cryptography.Hash.Sha256.hash32`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Cryptography/Hash/Sha256.lean#L336)) to `digest`, leaves all non-stack and non-`digest` memory unchanged, restores callee-saved registers, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 144 bytes on ARM64, 144 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_sha256_short`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `bytes`, `length`, `digest`.

### Reference

- [Lean reference](../../lean/Reference/LanternReference/Sha256Short.lean): `Lantern.Reference.Sha256Short.spec` backed by `ImportedEthLib` ([pinned `EthLib.Cryptography.Hash.Sha256.hash32`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Cryptography/Hash/Sha256.lean#L336)) via `Lantern.Reference.ExternalBridge`, with `Lantern.Reference.Sha256Short.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** ([`LanternProofs.X86_64.lantern_sha256_short.Equal`](../../tests/runner/lean/Registered/X86_64/lantern_sha256_short/Statement.lean)): `Lantern.X86_64.lantern_sha256_short.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = fun m a => a.byteCount m + 17 + Crypto.X86_64.callSteps (a.byteCount m)`, `stackBound = 656`, composed with `Lantern.Proofs.X86_64.CryptoCall.sha256_call`).
- **ARM64** ([`LanternProofs.ARM64.lantern_sha256_short.Equal`](../../tests/runner/lean/Registered/ARM64/lantern_sha256_short/Statement.lean)): `Lantern.ARM64.lantern_sha256_short.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = fun _ _ => 9000`, `stackBound = 560`, composed with `Lantern.Proofs.ARM64.CryptoCall.sha256_call`).
- **RISC-V** ([`LanternProofs.RISCV64.lantern_sha256_short.Equal`](../../tests/runner/lean/Registered/RISCV64/lantern_sha256_short/Statement.lean)): `Lantern.RISCV64.lantern_sha256_short.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = fun m a => 18 + 6 * a.byteCount m + 2 * (Crypto.RISCV64.callCode (a.byteCount m)).length`, `stackBound = 624`, composed with `Lantern.Proofs.RISCV64.CryptoCall.sha256_call`).

The proof uses the pinned scalar `crypto_sha256` machine image. The
[linked artifact check](../../tests/runner/check_sha256_short_linked.py)
compares the relocated wrapper and callee bytes at their recorded executable
addresses. It also checks linked accelerated SHA-256 bytes against the
accelerated dependency object. The scalar proof applies to the scalar profile.

The following command checks a Linux x86-64 build.

```bash
python3 -I tests/runner/check_sha256_short_linked.py \
  --target linux-x86_64 --directory build/linux-x86_64
```

Use the matching target and binary directory for each build. Link the macOS
executables on macOS before checking them. The check uses
`llvm-nm`, the target's crypto objects, and the pinned `asm-crypto` Git
checkout under `build/deps`.

The loader supplies the checked executable bytes and direct call targets. The
caller supplies the ABI state, stack and buffer permissions described above.
The RISC-V scalar theorem also uses the Sail board's RAM window from
`0x80000000` to `0x100000000`. Its linked-image test maps the verified
ELF code span and supplies an in-range stack and data at that placement.

Use the linked checker with `--riscv-lean` to generate kernel checks for each
distinct relocated RV64 call sequence in the selected binaries.

```bash
python3 -I tests/runner/check_sha256_short_linked.py \
  --target linux-riscv64 --directory build/linux-riscv64 \
  --riscv-lean build/sha256-short-rv-linked-certificate.lean
lake env lean build/sha256-short-rv-linked-certificate.lean
```

Run the [direct ABI vectors](../../tests/runner/check_sha256_short_vectors.py)
after building the Linux targets. The runner uses the Linux cross toolchains
and QEMU for ISAs other than the host. It checks lengths 0 through 96 at
each byte alignment and also covers overlapping readable inputs.

```bash
python3 -I tests/runner/check_sha256_short_vectors.py
```

## Type `Config`

The config values of the network, read at run time. Layout: the `CONFIG_*` offsets in include/lantern.inc.

### Rules

- Each value is a u64, little endian, except `CONFIG_TERMINAL_TOTAL_DIFFICULTY`, a Uint256 of 32 bytes, little endian; `CONFIG_TERMINAL_BLOCK_HASH`, a Hash32; `CONFIG_DEPOSIT_CONTRACT_ADDRESS`, 20 bytes then 12 zero bytes; and `CONFIG_PRESET_BASE` and `CONFIG_CONFIG_NAME`, a text: its length as a u64, then 64 bytes, its bytes and zero bytes after them.
- A Version takes the low 4 bytes of its u64; the other 4 bytes are 0.
- `CONFIG_BLOB_SCHEDULE` holds `CONFIG_BLOB_SCHEDULE_COUNT` entries of (EPOCH, MAX_BLOBS_PER_BLOCK), at most 32, in ascending EPOCH.
- `CONFIG_STATE_CACHE` holds the address of a [`StateCache`](state.md#type-statecache) that the caller keeps for every state root of the calls with this config, or 0. It is no value of the config file.
- `CONFIG_PUBKEY_CACHE` holds the address of a [`PubkeyCache`](block-processing.md#type-pubkeycache) that the caller keeps for the attestation signatures of the calls with this config, or 0. It is no value of the config file.
- `CONFIG_COMMITTEE_CACHE` holds the address of a [`CommitteeCache`](block-processing.md#type-committeecache) that the caller keeps for the committees of the calls with this config, or 0. It is no value of the config file.
- `CONFIG_SIZE` bytes.

## Type `Scratch`

Work memory for one call.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the buffer, this field included |
| 8 | `bytes` | size - 8 bytes | Work memory |

### Rules

- Starts at a multiple of 8.
- Its contents before the call do not change any result.
- L(n) = 24 + 8 * n bytes holds one `IndexList` of n entries.
- S(k) = `LANTERN_SCRATCH_FIXED` + k * L(n) bytes, with n the number of validators of the state of the call.
- A function that needs S(k) keeps its own lists at the end of the buffer and calls each callee with the front part: the same buffer with a smaller `size`. So a function that keeps j lists and calls a callee that needs S(i) needs S(j + i).
- After a call, the `size` field may hold another value; set it again before the next call.

## Type `IndexList`

A list of u64: a standalone asm-ssz Value of List[Uint64, VALIDATOR_REGISTRY_LIMIT].

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the buffer, this field included |
| 8 | `offset` | u64 | 24 |
| 16 | `count` | u64 | Number of entries |
| 24 | `entries` | u64 each | The numbers |

### Rules

- Starts at a multiple of 8.
- Room: (size - 24) / 8 entries.
- An output IndexList needs only its `size` set before the call.

## Type `Result`

The outcome of the spec checks of a call that changes a state and returned `LANTERN_OK`.

### Rules

- A u64.
- A function that changes no state has no `Result`: it returns the code of a failed check as its status, from 2 up.
- `LANTERN_VALID` (0) when every check held.
- Otherwise one of the `LANTERN_INVALID_*` codes in include/lantern.inc: the first check that failed.
- When it is not 0, a state the call changed is well formed but has no meaning, and outputs other than `result` may be unwritten.

## Results

<!-- CI generates the tick table for each function here. -->

### `lantern_integer_squareroot`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_saturating_sub`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_is_active_validator`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_is_eligible_for_activation_queue`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_is_eligible_for_activation`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_is_slashable_validator`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_is_compounding_withdrawal_credential`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_has_compounding_withdrawal_credential`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_max_effective_balance`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_compute_epoch_at_slot`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_compute_start_slot_at_epoch`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_compute_activation_exit_epoch`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_is_valid_merkle_branch`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_current_epoch`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_previous_epoch`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_block_root_at_slot`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_block_root`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_randao_mix`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_active_validator_indices`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_total_balance`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_total_active_balance`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_increase_balance`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_decrease_balance`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_has_flag`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_add_flag`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_finality_delay`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_is_in_inactivity_leak`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_eligible_validator_indices`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_unslashed_participating_indices`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_base_reward_per_increment`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_base_reward`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_compute_shuffled_permutation`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_compute_shuffled_index`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_get_seed`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_compute_proposer_index`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_compute_proposer_indices`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_beacon_proposer_indices`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_compute_fork_data_root`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_compute_domain`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_get_domain`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_compute_signing_root`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_sha256_short`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |
