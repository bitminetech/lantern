import EthLib.Consensus.Transition.Withdrawals
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_update_next_withdrawal_validator_index` (`docs/reference/block-processing.md`,
`EthLib.Consensus.updateNextWithdrawalValidatorIndex`).

Role: L1. Leaf function (`<fork>.o`, capella..gloas × 2 presets). Status `LANTERN_OK` (0) always.
Arguments: `(state, withdrawals)` where `state` points to a `BeaconState` buffer and
`withdrawals` points to a `Withdrawals` value (`List Withdrawal MAX_WITHDRAWALS_PER_PAYLOAD`).
-/
namespace Lantern.Reference.UpdateNextWithdrawalValidatorIndex

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- ABI, preset, and fork arguments of
`lantern_update_next_withdrawal_validator_index(state, withdrawals)`. -/
structure Args where
  preset : Preset
  fork : Fork
  state : Nat
  withdrawals : Nat
  deriving DecidableEq, Repr

/-- Pointer arguments in core ABI order (`state`, `withdrawals`). -/
def argsList (a : Args) : List Nat := [a.state, a.withdrawals]

/-- Map `Lantern.Models.Preset` to `EthLib.Consensus.Preset`. -/
def toEthLibPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => EthLib.Consensus.Preset.mainnet
  | .minimal => EthLib.Consensus.Preset.minimal

/-- Supported forks for `lantern_update_next_withdrawal_validator_index` (`capella..gloas`). -/
def isSupportedFork : Fork → Bool
  | .capella | .deneb | .electra | .fulu | .gloas => true
  | _ => false

/-- Byte offset of `BeaconState.validators.count` (`BeaconState_validators + 8`,
`include/types.inc`). -/
def validatorsCountOffset : Preset → Nat
  | .mainnet => 0x80130
  | .minimal => 0x1130

/-- Byte offset of `BeaconState.next_withdrawal_validator_index` (`include/types.inc`). -/
def nextWithdrawalValidatorIndexOffset (p : Preset) (fk : Fork) : Nat :=
  match p, fk with
  | .mainnet, .gloas => 0x29c280
  | .mainnet, _ => 0x29c270
  | .minimal, .gloas => 0x2880
  | .minimal, _ => 0x2870

/-- Minimum fixed-part byte span of `BeaconState` covering `validators` and
`next_withdrawal_validator_index`. -/
def beaconStateMinBytes (p : Preset) (fk : Fork) : Nat :=
  nextWithdrawalValidatorIndexOffset p fk + 8

/-- `MAX_WITHDRAWALS_PER_PAYLOAD` for each build preset (`include/{mainnet,minimal}/preset.inc`). -/
def maxWithdrawalsPerPayload : Preset → Nat
  | .mainnet => 16
  | .minimal => 4

/-- `MAX_VALIDATORS_PER_WITHDRAWALS_SWEEP` for each build preset
(`include/{mainnet,minimal}/preset.inc`). -/
def maxValidatorsPerWithdrawalsSweep : Preset → Nat
  | .mainnet => 16384
  | .minimal => 16

/-- Stride of one `Withdrawal` entry in memory (`Withdrawal__mem = 48` bytes). -/
def withdrawalStride : Nat := 48

/-- Total accessible byte span of a `Withdrawals` list value with `listCount m w` entries. -/
def withdrawalsBytes (m : Memory) (w : Nat) : Nat :=
  24 + listCount m w * withdrawalStride

private theorem readLE_lt (m : Memory) (a : Nat) : ∀ w, readLE m a w < 256 ^ w
  | 0 => by simp [readLE]
  | w + 1 => by
    have ih := readLE_lt m (a + 1) w
    have hb : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    simp only [readLE, Nat.pow_succ]
    omega

theorem u64At_lt (m : Memory) (a : Nat) : u64At m a < 2 ^ 64 := by
  have h := readLE_lt m a 8
  have e : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  rwa [e] at h

/-- Read `state.validators.count` from memory. -/
def validatorsCount (m : Memory) (a : Args) : Nat :=
  u64At m (a.state + validatorsCountOffset a.preset)

/-- Read `state.next_withdrawal_validator_index` from memory. -/
def nextValidatorIndex (m : Memory) (a : Args) : Nat :=
  u64At m (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork)

/-- Read the last withdrawal's `validator_index` from memory (`withdrawals[-1].validator_index`). -/
def lastValidatorIndex (m : Memory) (a : Args) : Nat :=
  u64At m (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8)

/-- Read entry `i` of a `Withdrawals` list at `w` into `EthLib.Consensus.Withdrawal`. -/
def withdrawalAt (m : Memory) (w i : Nat) : EthLib.Consensus.Withdrawal where
  index := UInt64.ofNat (u64At m (w + 24 + i * withdrawalStride))
  validatorIndex := UInt64.ofNat (u64At m (w + 24 + i * withdrawalStride + 8))
  address := Vector.ofFn fun j : Fin 20 => byteAt m (w + 24 + i * withdrawalStride + 16 + j.val)
  amount := UInt64.ofNat (u64At m (w + 24 + i * withdrawalStride + 40))

/-- Read the `Withdrawals` array at `w` from memory. -/
def withdrawalsAt (m : Memory) (w : Nat) : Array EthLib.Consensus.Withdrawal :=
  Array.ofFn fun i : Fin (listCount m w) => withdrawalAt m w i.val

private def defaultValidator : EthLib.Consensus.Validator where
  pubkey := ⟨Vector.replicate 48 0⟩
  withdrawalCredentials := Vector.replicate 32 0
  effectiveBalance := 0
  slashed := false
  activationEligibilityEpoch := 0
  activationEpoch := 0
  exitEpoch := 0
  withdrawableEpoch := 0

/-- Construct an `EthLib.Consensus.BeaconState (toEthLibPreset p) .glamsterdam` from
memory at `a`, carrying `validators.data.size` and `nextWithdrawalValidatorIndex`. -/
def stateAt (p : Preset) (fk : Fork) (m : Memory) (a : Nat) :
    EthLib.Consensus.BeaconState (toEthLibPreset p) .glamsterdam where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := 0
  forkVersions := ⟨Vector.replicate 4 0, Vector.replicate 4 0, 0⟩
  latestBlockHeader := ⟨0, 0, Vector.replicate 32 0, Vector.replicate 32 0, Vector.replicate 32 0⟩
  blockRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  stateRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  historicalRoots := ⟨#[], by simp⟩
  eth1Data := fun _ => ⟨Vector.replicate 32 0, 0, Vector.replicate 32 0⟩
  eth1DataVotes := fun _ => ⟨#[], by simp⟩
  eth1DepositIndex := fun _ => 0
  validators := .ofData (Array.replicate (u64At m (a + validatorsCountOffset p)) defaultValidator)
    (by rfl)
  balances := ⟨#[], by cases p <;> decide⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[], by rfl⟩
  currentEpochParticipation := fun _ => ⟨#[], by rfl⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[], by rfl⟩
  currentSyncCommittee := fun _ => .of (EthLib.Consensus.SyncCommittee.empty _)
  nextSyncCommittee := fun _ => .of (EthLib.Consensus.SyncCommittee.empty _)
  latestExecutionPayloadHeader := fun h => absurd h (by decide)
  latestBlockHash := fun _ => Vector.replicate 32 0
  nextWithdrawalIndex := fun _ => 0
  nextWithdrawalValidatorIndex := fun _ =>
    UInt64.ofNat (u64At m (a + nextWithdrawalValidatorIndexOffset p fk))
  historicalSummaries := fun _ => ⟨#[], by simp⟩
  depositRequestsStartIndex := fun _ => 0
  depositBalanceToConsume := fun _ => 0
  exitBalanceToConsume := fun _ => 0
  earliestExitEpoch := fun _ => 0
  consolidationBalanceToConsume := fun _ => 0
  earliestConsolidationEpoch := fun _ => 0
  pendingDeposits := fun _ => ⟨#[], by rfl⟩
  pendingPartialWithdrawals := fun _ => ⟨#[], by rfl⟩
  pendingConsolidations := fun _ => ⟨#[], by rfl⟩
  proposerLookahead := fun _ => Vector.replicate _ 0
  builders := fun _ => ⟨#[]⟩
  nextWithdrawalBuilderIndex := fun _ => 0
  executionPayloadAvailability := fun _ => ⟨Vector.replicate _ false⟩
  builderPendingPayments := fun _ =>
    .ofVector (Vector.replicate _ EthLib.Consensus.BuilderPendingPayment.empty)
  builderPendingWithdrawals := fun _ => ⟨#[]⟩
  latestExecutionPayloadBid := fun _ =>
    { parentBlockHash := Vector.replicate 32 0
      parentBlockRoot := Vector.replicate 32 0
      blockHash := Vector.replicate 32 0
      prevRandao := Vector.replicate 32 0
      feeRecipient := Vector.replicate 20 0
      gasLimit := 0
      builderIndex := 0
      slot := 0
      value := 0
      executionPayment := 0
      blobKzgCommitments := ⟨#[], by cases p <;> decide⟩
      executionRequestsRoot := Vector.replicate 32 0
      inclusionListBits := fun h => absurd h (by decide) }
  payloadExpectedWithdrawals := fun _ => ⟨#[], by cases p <;> decide⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))

private theorem stateAt_validators_size (p : Preset) (fk : Fork) (m : Memory) (a : Nat) :
    (stateAt p fk m a).validators.data.size = u64At m (a + validatorsCountOffset p) := by
  dsimp only [stateAt, EthLib.Serialization.Ssz.RootedForkList.ofData]
  exact Array.size_replicate

private theorem stateAt_nextWithdrawalValidatorIndex (p : Preset) (fk : Fork) (m : Memory) (a : Nat)
    (h : EthLib.Base.Fork.shapella ≤ EthLib.Base.Fork.glamsterdam) :
    (stateAt p fk m a).nextWithdrawalValidatorIndex h =
      UInt64.ofNat (u64At m (a + nextWithdrawalValidatorIndexOffset p fk)) := rfl

private theorem maxWithdrawalsPerPayload_eq (p : Preset) :
    (toEthLibPreset p).MAX_WITHDRAWALS_PER_PAYLOAD.toNat = maxWithdrawalsPerPayload p := by
  cases p <;> decide

private theorem maxValidatorsPerWithdrawalsSweep_eq (p : Preset) :
    (toEthLibPreset p).MAX_VALIDATORS_PER_WITHDRAWALS_SWEEP =
      UInt64.ofNat (maxValidatorsPerWithdrawalsSweep p) := by
  cases p <;> decide

private theorem maxValidatorsPerWithdrawalsSweep_lt (p : Preset) :
    maxValidatorsPerWithdrawalsSweep p < 2 ^ 64 := by
  cases p <;> decide

private theorem maxWithdrawalsPerPayload_pos (p : Preset) :
    0 < maxWithdrawalsPerPayload p := by
  cases p <;> decide

/-- EthLib reference next withdrawal validator index from
`EthLib.Consensus.updateNextWithdrawalValidatorIndex`. -/
def expectedNextWithdrawalValidatorIndex (m : Memory) (a : Args) :
    Except EthLib.Consensus.AccessorError Nat :=
  (EthLib.Consensus.updateNextWithdrawalValidatorIndex (stateAt a.preset a.fork m a.state)
    (by decide : EthLib.Base.Fork.shapella ≤ EthLib.Base.Fork.glamsterdam)
    (withdrawalsAt m a.withdrawals)).map fun st' =>
      (st'.nextWithdrawalValidatorIndex
        (by decide : EthLib.Base.Fork.shapella ≤ EthLib.Base.Fork.glamsterdam)).toNat

private theorem back?_ofFn {α : Type} (f : Nat → α) (n : Nat) (h : 0 < n) :
    (Array.ofFn fun i : Fin n => f i.val).back? = some (f (n - 1)) := by
  rw [Array.back?]
  have hsz : (Array.ofFn fun i : Fin n => f i.val).size = n := Array.size_ofFn
  have hlt : (Array.ofFn fun i : Fin n => f i.val).size - 1 <
      (Array.ofFn fun i : Fin n => f i.val).size := by rw [hsz]; omega
  rw [Array.getElem?_eq_getElem hlt]
  simp only [Array.getElem_ofFn, hsz]

private theorem addChecked_eq (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (hsum : x + y < 2 ^ 64) :
    EthLib.Consensus.liftArith
      (EthLib.Base.Uint64.addChecked (UInt64.ofNat x) (UInt64.ofNat y)) =
      .ok (UInt64.ofNat x + UInt64.ofNat y) := by
  have hxNat : (UInt64.ofNat x).toNat = x := UInt64.toNat_ofNat_of_lt' hx
  have hyNat : (UInt64.ofNat y).toNat = y := UInt64.toNat_ofNat_of_lt' hy
  have hsum' : (UInt64.ofNat x).toNat + (UInt64.ofNat y).toNat < 2 ^ 64 := by
    rw [hxNat, hyNat]; exact hsum
  have hadd : EthLib.Base.Uint64.addChecked (UInt64.ofNat x) (UInt64.ofNat y) =
      .ok (UInt64.ofNat x + UInt64.ofNat y) := by
    unfold EthLib.Base.Uint64.addChecked
    simp only [hsum', ↓reduceIte]
  unfold EthLib.Consensus.liftArith
  rw [hadd]
  rfl

private theorem updateNextWithdrawalValidatorIndex_map_eq
    {pr : EthLib.Consensus.Preset} {fk : EthLib.Base.Fork}
    (st : EthLib.Consensus.BeaconState pr fk) (h : EthLib.Base.Fork.shapella ≤ fk)
    (ws : Array EthLib.Consensus.Withdrawal) :
    (EthLib.Consensus.updateNextWithdrawalValidatorIndex st h ws).map
      (fun st' => (st'.nextWithdrawalValidatorIndex h).toNat) =
    (do
      let next ← EthLib.Consensus.nextSweepStart st h ws
      let count := st.validators.data.size
      if count = 0 then throw (.arith .divisionByZero)
      return (next.toNat % count).toUInt64.toNat) := by
  unfold EthLib.Consensus.updateNextWithdrawalValidatorIndex
  cases hns : EthLib.Consensus.nextSweepStart st h ws with
  | error e => simp [bind, Except.bind, Except.map]
  | ok next =>
    dsimp only [bind, Except.bind]
    by_cases hc : st.validators.data.size = 0
    · simp [hc, throw, throwThe, MonadExceptOf.throw, Except.map]
    · simp [hc, pure, Except.pure, Except.map]

private theorem toUInt64_toNat_of_lt {n : Nat} (hn : n < 2 ^ 64) :
    n.toUInt64.toNat = n :=
  UInt64.toNat_ofNat_of_lt' hn

theorem expectedNextWithdrawalValidatorIndex_full {m : Memory} {a : Args}
    (hcnt : 0 < validatorsCount m a)
    (hfull : listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset)
    (hnoOv : lastValidatorIndex m a + 1 < 2 ^ 64) :
    expectedNextWithdrawalValidatorIndex m a =
      .ok ((lastValidatorIndex m a + 1) % validatorsCount m a) := by
  have hpos : 0 < listCount m a.withdrawals := by
    rw [hfull]; exact maxWithdrawalsPerPayload_pos a.preset
  have hback : (withdrawalsAt m a.withdrawals).back? =
      some (withdrawalAt m a.withdrawals (listCount m a.withdrawals - 1)) :=
    back?_ofFn (withdrawalAt m a.withdrawals) (listCount m a.withdrawals) hpos
  have hsz_ws : (withdrawalsAt m a.withdrawals).size =
      (toEthLibPreset a.preset).MAX_WITHDRAWALS_PER_PAYLOAD.toNat := by
    unfold withdrawalsAt
    rw [Array.size_ofFn, hfull, maxWithdrawalsPerPayload_eq]
  have hlast_lt : lastValidatorIndex m a < 2 ^ 64 := u64At_lt m _
  have hadd : EthLib.Consensus.liftArith
      (EthLib.Base.Uint64.addChecked
        (withdrawalAt m a.withdrawals (listCount m a.withdrawals - 1)).validatorIndex 1) =
      .ok (UInt64.ofNat (lastValidatorIndex m a) + UInt64.ofNat 1) :=
    addChecked_eq (lastValidatorIndex m a) 1 hlast_lt (by decide) hnoOv
  have hns : EthLib.Consensus.nextSweepStart (stateAt a.preset a.fork m a.state)
      (by decide) (withdrawalsAt m a.withdrawals) =
      .ok (UInt64.ofNat (lastValidatorIndex m a) + UInt64.ofNat 1) := by
    unfold EthLib.Consensus.nextSweepStart
    rw [hback]
    dsimp only
    simp only [hsz_ws, ↓reduceIte]
    exact hadd
  have hsum_toNat : (UInt64.ofNat (lastValidatorIndex m a) + UInt64.ofNat 1).toNat =
      lastValidatorIndex m a + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' hlast_lt,
      UInt64.toNat_ofNat_of_lt' (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt hnoOv]
  have hne0 : (stateAt a.preset a.fork m a.state).validators.data.size ≠ 0 := by
    rw [stateAt_validators_size]; exact Nat.ne_of_gt hcnt
  have hmod_lt : (lastValidatorIndex m a + 1) % validatorsCount m a < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mod_le _ _) hnoOv
  unfold expectedNextWithdrawalValidatorIndex
  rw [updateNextWithdrawalValidatorIndex_map_eq, hns]
  dsimp only [bind, Except.bind]
  simp only [hne0, ↓reduceIte]
  simp only [pure, Except.pure, stateAt_validators_size, hsum_toNat]
  change Except.ok (((lastValidatorIndex m a + 1) % validatorsCount m a).toUInt64.toNat) = _
  rw [toUInt64_toNat_of_lt hmod_lt]

theorem expectedNextWithdrawalValidatorIndex_sweep {m : Memory} {a : Args}
    (hcnt : 0 < validatorsCount m a)
    (hnfull : listCount m a.withdrawals ≠ maxWithdrawalsPerPayload a.preset)
    (hnoOv : nextValidatorIndex m a + maxValidatorsPerWithdrawalsSweep a.preset < 2 ^ 64) :
    expectedNextWithdrawalValidatorIndex m a =
      .ok ((nextValidatorIndex m a + maxValidatorsPerWithdrawalsSweep a.preset) %
        validatorsCount m a) := by
  have hnext_lt : nextValidatorIndex m a < 2 ^ 64 := u64At_lt m _
  have hsweep_lt : maxValidatorsPerWithdrawalsSweep a.preset < 2 ^ 64 :=
    maxValidatorsPerWithdrawalsSweep_lt a.preset
  have hadd : EthLib.Consensus.liftArith
      (EthLib.Base.Uint64.addChecked
        ((stateAt a.preset a.fork m a.state).nextWithdrawalValidatorIndex (by decide))
        (toEthLibPreset a.preset).MAX_VALIDATORS_PER_WITHDRAWALS_SWEEP) =
      .ok (UInt64.ofNat (nextValidatorIndex m a) +
        UInt64.ofNat (maxValidatorsPerWithdrawalsSweep a.preset)) := by
    rw [stateAt_nextWithdrawalValidatorIndex, maxValidatorsPerWithdrawalsSweep_eq]
    exact addChecked_eq (nextValidatorIndex m a) (maxValidatorsPerWithdrawalsSweep a.preset)
      hnext_lt hsweep_lt hnoOv
  have hns : EthLib.Consensus.nextSweepStart (stateAt a.preset a.fork m a.state)
      (by decide) (withdrawalsAt m a.withdrawals) =
      .ok (UInt64.ofNat (nextValidatorIndex m a) +
        UInt64.ofNat (maxValidatorsPerWithdrawalsSweep a.preset)) := by
    unfold EthLib.Consensus.nextSweepStart
    cases hback : (withdrawalsAt m a.withdrawals).back? with
    | none => exact hadd
    | some last =>
      dsimp only
      have hne_sz : (withdrawalsAt m a.withdrawals).size ≠
          (toEthLibPreset a.preset).MAX_WITHDRAWALS_PER_PAYLOAD.toNat := by
        unfold withdrawalsAt
        rw [Array.size_ofFn, maxWithdrawalsPerPayload_eq]
        exact hnfull
      simp only [hne_sz, ↓reduceIte]
      exact hadd
  have hsum_toNat : (UInt64.ofNat (nextValidatorIndex m a) +
      UInt64.ofNat (maxValidatorsPerWithdrawalsSweep a.preset)).toNat =
      nextValidatorIndex m a + maxValidatorsPerWithdrawalsSweep a.preset := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' hnext_lt,
      UInt64.toNat_ofNat_of_lt' hsweep_lt, Nat.mod_eq_of_lt hnoOv]
  have hne0 : (stateAt a.preset a.fork m a.state).validators.data.size ≠ 0 := by
    rw [stateAt_validators_size]; exact Nat.ne_of_gt hcnt
  have hmod_lt : (nextValidatorIndex m a + maxValidatorsPerWithdrawalsSweep a.preset) %
      validatorsCount m a < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mod_le _ _) hnoOv
  unfold expectedNextWithdrawalValidatorIndex
  rw [updateNextWithdrawalValidatorIndex_map_eq, hns]
  dsimp only [bind, Except.bind]
  simp only [hne0, ↓reduceIte]
  simp only [pure, Except.pure, stateAt_validators_size, hsum_toNat]
  change Except.ok (((nextValidatorIndex m a + maxValidatorsPerWithdrawalsSweep a.preset) %
    validatorsCount m a).toUInt64.toNat) = _
  rw [toUInt64_toNat_of_lt hmod_lt]

/-- Caller must:
- `a.fork` is in `capella..gloas`.
- `state` is an 8-byte aligned, non-wrapping `BeaconState` buffer of at least
  `beaconStateMinBytes a.preset a.fork` bytes.
- `state.validators.count > 0` (`0 < validatorsCount m a`) so modulo by the validator count
  is well-defined.
- `withdrawals` is an 8-byte aligned, non-wrapping `Withdrawals` value with
  `listCount m a.withdrawals ≤ maxWithdrawalsPerPayload a.preset`.
- `state` and `withdrawals` are byte-disjoint.
- When `listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset`, the last withdrawal's
  `validator_index` is `< 2^64 - 1` so `EthLib.Consensus.nextSweepStart` does not overflow.
- When `listCount m a.withdrawals ≠ maxWithdrawalsPerPayload a.preset`,
  `state.next_withdrawal_validator_index + MAX_VALIDATORS_PER_WITHDRAWALS_SWEEP < 2^64`
  so `EthLib.Consensus.nextSweepStart` does not overflow. -/
def entry (m : Memory) (a : Args) : Prop :=
  isSupportedFork a.fork = true ∧
  a.state % 8 = 0 ∧ Fits a.state (beaconStateMinBytes a.preset a.fork) ∧
  0 < validatorsCount m a ∧
  a.withdrawals % 8 = 0 ∧
  listCount m a.withdrawals ≤ maxWithdrawalsPerPayload a.preset ∧
  Fits a.withdrawals (withdrawalsBytes m a.withdrawals) ∧
  Apart a.state (beaconStateMinBytes a.preset a.fork) a.withdrawals (withdrawalsBytes m a.withdrawals) ∧
  (listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset →
    lastValidatorIndex m a + 1 < 2 ^ 64) ∧
  (listCount m a.withdrawals ≠ maxWithdrawalsPerPayload a.preset →
    nextValidatorIndex m a + maxValidatorsPerWithdrawalsSweep a.preset < 2 ^ 64)

/-- Declared readable footprint: the `state` fixed prefix and `withdrawals` header/entries. -/
def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state (beaconStateMinBytes a.preset a.fork) p ∨
  Within a.withdrawals (withdrawalsBytes m a.withdrawals) p

/-- Declared writable (and portable `state`) footprint: the `state` fixed prefix. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state (beaconStateMinBytes a.preset a.fork) p

/-- Reference behaviour: always returns `LANTERN_OK` (`0`), updates
`state.next_withdrawal_validator_index` to match `EthLib.Consensus.updateNextWithdrawalValidatorIndex`,
and preserves all other bytes in `state`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧
  let off := nextWithdrawalValidatorIndexOffset a.preset a.fork
  (∃ nextIdx, expectedNextWithdrawalValidatorIndex m a = .ok nextIdx ∧
    HoldsU64 m' (a.state + off) nextIdx) ∧
  (∀ i, i < beaconStateMinBytes a.preset a.fork →
    ¬(off ≤ i ∧ i < off + 8) → m' (addr (a.state + i)) = m (addr (a.state + i)))

/-- Function contract for `lantern_update_next_withdrawal_validator_index`
(`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_update_next_withdrawal_validator_index"
  entry := entry
  readable := readable
  writable := writable
  state := writable
  resourceFootprint _ _ _ := False
  result := result
  sufficient _ _ := True
  secret _ _ _ := False
  callees := []
  effects _ _ _ effs := effs = []
  stackBound
    | .x86_64, _, _ => 8
    | .arm64, _, _ => 0
    | .riscv64, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ h
  rw [h.1]
  decide

end Lantern.Reference.UpdateNextWithdrawalValidatorIndex
