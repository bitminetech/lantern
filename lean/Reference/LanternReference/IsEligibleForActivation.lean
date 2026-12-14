import LanternReference.Common
import EthLib.Consensus.Accessors

/-!
EthLib-backed reference and ISA-independent contract for `lantern_is_eligible_for_activation`
(`docs/reference/helpers.md`, `EthLib.Consensus.isEligibleForActivation`).

Role: L1. Leaf function. Status `LANTERN_OK` (0) always.
Arguments: `(state, validator, out)` where `state` points to a `BeaconState` buffer
(preset-dependent fixed size ≥ `beaconStateMinBytes preset`), `validator` points to a
128-byte `Validator`, and `out` points to an 8-byte `Boolean` (`0` or `1`).
-/
namespace Lantern.Reference.IsEligibleForActivation

open Lantern.Reference Lantern.Contract Lantern.Models

/-- ABI and preset arguments of `lantern_is_eligible_for_activation(state, validator, out)`. -/
structure Args where
  preset : Preset
  state : Nat
  validator : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Extract the pointer argument list in core ABI order. -/
def argsList (a : Args) : List Nat := [a.state, a.validator, a.out]

/-- Map `Lantern.Models.Preset` to `EthLib.Consensus.Preset`. -/
def toEthLibPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => EthLib.Consensus.Preset.mainnet
  | .minimal => EthLib.Consensus.Preset.minimal

/-- Byte offset of `BeaconState.finalized_checkpoint.epoch` (`include/types.inc`),
invariant across all 8 forks (`phase0`..`gloas`) and parameterized by preset. -/
def finalizedEpochOffset : Preset → Nat
  | .mainnet => 0x2901c0
  | .minimal => 0x1bc0

/-- Minimum fixed-part byte size of a valid `BeaconState` (`phase0` fixed size,
covering through `finalized_checkpoint`). -/
def beaconStateMinBytes : Preset → Nat
  | .mainnet => 0x2901e8
  | .minimal => 0x1be8

private theorem readLE_lt (m : Memory) (a : Nat) : ∀ w, readLE m a w < 256 ^ w
  | 0 => by simp [readLE]
  | w + 1 => by
    have ih := readLE_lt m (a + 1) w
    have hb : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    simp only [readLE, Nat.pow_succ]
    omega

theorem u64At_lt (m : Memory) (a : Nat) : u64At m a < 2 ^ 64 := by
  have h := readLE_lt m a 8
  simpa [u64At] using h

/-- Read a `Validator` value from memory at `a` into `EthLib.Consensus.Validator`. -/
def validatorAt (m : Memory) (a : Nat) : EthLib.Consensus.Validator where
  pubkey := ⟨Vector.ofFn fun i : Fin 48 => byteAt m (a + i.val)⟩
  withdrawalCredentials := Vector.ofFn fun i : Fin 32 => byteAt m (a + 48 + i.val)
  effectiveBalance := UInt64.ofNat (u64At m (a + 80))
  slashed := u8At m (a + 88) ≠ 0
  activationEligibilityEpoch := UInt64.ofNat (u64At m (a + 96))
  activationEpoch := UInt64.ofNat (u64At m (a + 104))
  exitEpoch := UInt64.ofNat (u64At m (a + 112))
  withdrawableEpoch := UInt64.ofNat (u64At m (a + 120))

private theorem not_since_altair {added : EthLib.Base.Fork}
    (later : .altair ≤ added) (since : added ≤ .phase0) : False :=
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (by decide : EthLib.Base.Fork.phase0 < .altair)
    (Nat.le_trans later since))

/-- Construct an `EthLib.Consensus.BeaconState` from memory at `a`, reading
`finalizedCheckpoint.epoch` at `a + finalizedEpochOffset p`. -/
def stateAt (p : Preset) (m : Memory) (a : Nat) :
    EthLib.Consensus.BeaconState (toEthLibPreset p) .phase0 where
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
  validators := .ofData #[] (by cases p <;> decide)
  balances := ⟨#[], by cases p <;> decide⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun _ => ⟨#[], by simp⟩
  currentEpochAttestations := fun _ => ⟨#[], by simp⟩
  previousEpochParticipation := fun s => (not_since_altair (by decide) s).elim
  currentEpochParticipation := fun s => (not_since_altair (by decide) s).elim
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨UInt64.ofNat (u64At m (a + finalizedEpochOffset p)), Vector.replicate 32 0⟩
  inactivityScores := fun s => (not_since_altair (by decide) s).elim
  currentSyncCommittee := fun s => (not_since_altair (by decide) s).elim
  nextSyncCommittee := fun s => (not_since_altair (by decide) s).elim
  latestExecutionPayloadHeader := fun d => (not_since_altair (by decide) d.1).elim
  latestBlockHash := fun s => (not_since_altair (by decide) s).elim
  nextWithdrawalIndex := fun s => (not_since_altair (by decide) s).elim
  nextWithdrawalValidatorIndex := fun s => (not_since_altair (by decide) s).elim
  historicalSummaries := fun s => (not_since_altair (by decide) s).elim
  depositRequestsStartIndex := fun d => (not_since_altair (by decide) d.1).elim
  depositBalanceToConsume := fun s => (not_since_altair (by decide) s).elim
  exitBalanceToConsume := fun s => (not_since_altair (by decide) s).elim
  earliestExitEpoch := fun s => (not_since_altair (by decide) s).elim
  consolidationBalanceToConsume := fun s => (not_since_altair (by decide) s).elim
  earliestConsolidationEpoch := fun s => (not_since_altair (by decide) s).elim
  pendingDeposits := fun s => (not_since_altair (by decide) s).elim
  pendingPartialWithdrawals := fun s => (not_since_altair (by decide) s).elim
  pendingConsolidations := fun s => (not_since_altair (by decide) s).elim
  proposerLookahead := fun s => (not_since_altair (by decide) s).elim
  builders := fun s => (not_since_altair (by decide) s).elim
  nextWithdrawalBuilderIndex := fun s => (not_since_altair (by decide) s).elim
  executionPayloadAvailability := fun s => (not_since_altair (by decide) s).elim
  builderPendingPayments := fun s => (not_since_altair (by decide) s).elim
  builderPendingWithdrawals := fun s => (not_since_altair (by decide) s).elim
  latestExecutionPayloadBid := fun s => (not_since_altair (by decide) s).elim
  payloadExpectedWithdrawals := fun s => (not_since_altair (by decide) s).elim
  ptcWindow := fun s => (not_since_altair (by decide) s).elim

/-- EthLib reference predicate: `EthLib.Consensus.isEligibleForActivation`. -/
def eligibleBool (m : Memory) (a : Args) : Bool :=
  EthLib.Consensus.isEligibleForActivation (stateAt a.preset m a.state) (validatorAt m a.validator)

private theorem uint64_ofNat_toNat_eq (n : Nat) (h : n < 2 ^ 64) :
    (UInt64.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

private theorem uint64_le_iff {x y : UInt64} : x ≤ y ↔ x.toNat ≤ y.toNat := Iff.rfl

theorem eligibleBool_eq (m : Memory) (a : Args) :
    eligibleBool m a =
      decide (u64At m (a.validator + 96) ≤ u64At m (a.state + finalizedEpochOffset a.preset) ∧
        u64At m (a.validator + 104) = 2 ^ 64 - 1) := by
  unfold eligibleBool EthLib.Consensus.isEligibleForActivation stateAt validatorAt
  simp only [Bool.decide_and]
  have hElig : (UInt64.ofNat (u64At m (a.validator + 96))).toNat = u64At m (a.validator + 96) :=
    uint64_ofNat_toNat_eq _ (u64At_lt m _)
  have hFin : (UInt64.ofNat (u64At m (a.state + finalizedEpochOffset a.preset))).toNat =
      u64At m (a.state + finalizedEpochOffset a.preset) :=
    uint64_ofNat_toNat_eq _ (u64At_lt m _)
  have hAct : (UInt64.ofNat (u64At m (a.validator + 104))).toNat = u64At m (a.validator + 104) :=
    uint64_ofNat_toNat_eq _ (u64At_lt m _)
  have hFar : EthLib.Consensus.FAR_FUTURE_EPOCH = UInt64.ofNat (2 ^ 64 - 1) := rfl
  have hFarNat : (UInt64.ofNat (2 ^ 64 - 1)).toNat = 2 ^ 64 - 1 :=
    uint64_ofNat_toNat_eq _ (by decide)
  have hBeq : (UInt64.ofNat (u64At m (a.validator + 104)) == EthLib.Consensus.FAR_FUTURE_EPOCH) =
      decide (u64At m (a.validator + 104) = 2 ^ 64 - 1) := by
    rw [hFar]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro heq
      have ht := congrArg UInt64.toNat heq
      rwa [hAct, hFarNat] at ht
    · intro heq; rw [heq]
  simp only [uint64_le_iff, hElig, hFin, hBeq]

/-- Caller must:
- `state` is an 8-byte aligned, non-wrapping `BeaconState` buffer of at least
  `beaconStateMinBytes a.preset` bytes.
- `validator` is an 8-byte aligned, non-wrapping 128-byte `Validator` buffer.
- `out` is an 8-byte aligned, non-wrapping 8-byte `Boolean` output buffer.
- `out` is byte-disjoint from `state` and `validator`. -/
def entry (_m : Memory) (a : Args) : Prop :=
  a.state % 8 = 0 ∧ Fits a.state (beaconStateMinBytes a.preset) ∧
  a.validator % 8 = 0 ∧ Fits a.validator 128 ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧
  Apart a.out 8 a.state (beaconStateMinBytes a.preset) ∧
  Apart a.out 8 a.validator 128

/-- Declared readable footprint: the `state` fixed prefix and `validator` input buffer. -/
def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state (beaconStateMinBytes a.preset) p ∨ Within a.validator 128 p

/-- Declared writable footprint: the 8-byte `out` buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

/-- Reference behaviour: always returns `LANTERN_OK` (0) and writes `1` or `0` (as u64)
matching `EthLib.Consensus.isEligibleForActivation`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (if eligibleBool m a then 1 else 0)

/-- Function contract for `lantern_is_eligible_for_activation` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_is_eligible_for_activation"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  stackBound
    | .x86_64, _, _ => 8
    | .arm64, _, _ => 0
    | .riscv64, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ h
  rw [h.1]
  decide

end Lantern.Reference.IsEligibleForActivation
