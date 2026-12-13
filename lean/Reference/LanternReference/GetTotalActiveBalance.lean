import EthLib.Consensus.Accessors
import LanternReference.Common
import LanternReference.GetCurrentEpoch

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_get_total_active_balance` (`docs/reference/helpers.md`,
`EthLib.Consensus.getTotalActiveBalance`).

Role: L1. Calls `lantern_get_current_epoch` (transitively `lantern_compute_epoch_at_slot`)
across all 8 forks (`phase0`..`gloas`) and both presets (`mainnet`/`minimal`).
Arguments: `(state, scratch, out)` where `state` points to a `BeaconState` buffer,
`scratch` points to a `Scratch` buffer (with 8-byte `size` header), and `out` points to
an 8-byte `u64` output buffer.
- If `scratch.size < 32 + 8 * state.validators.count`, returns `LANTERN_BUFFER_TOO_SMALL` (`1`)
  and leaves `out` unchanged.
- Otherwise, writes `max EFFECTIVE_BALANCE_INCREMENT (sum active effective_balance)`
  matching `EthLib.Consensus.getTotalActiveBalance` to `out` and returns `LANTERN_OK` (`0`).
- If the sum cannot be represented as a `u64`, returns `LANTERN_INVALID_OVERFLOW` (`4`).
-/
namespace Lantern.Reference.GetTotalActiveBalance

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- ABI and preset arguments of `lantern_get_total_active_balance(state, scratch, out)`. -/
structure Args where
  preset : Preset
  state : Nat
  scratch : Nat
  out : Nat
  fork : Fork
  stateBytes : Nat
  scratchBytes : Nat
  deriving DecidableEq, Repr

/-- Pointer arguments in core ABI order (`state`, `scratch`, `out`). -/
def argsList (a : Args) : List Nat := [a.state, a.scratch, a.out]

/-- Map `Lantern.Models.Preset` to `EthLib.Consensus.Preset`. -/
def toEthLibPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => EthLib.Consensus.Preset.mainnet
  | .minimal => EthLib.Consensus.Preset.minimal

/-- Byte offset of `BeaconState.slot` (`include/types.inc`), invariant across all 8 forks. -/
def beaconStateSlotOffset : Nat := 0x30

/-- Byte offset of `BeaconState.validators` `PartRef` (`BeaconState_validators` in
`include/lantern.inc`), invariant across all 8 forks and parameterized by preset. -/
def validatorsOffset : Preset → Nat
  | .mainnet => 0x80128
  | .minimal => 0x1128

/-- Byte offset of `BeaconState.validators.count` (`validatorsOffset + 8`). -/
def validatorsCountOffset (p : Preset) : Nat :=
  validatorsOffset p + 8

/-- Minimum fixed-part byte size of a valid `BeaconState` (`phase0` fixed size). -/
def beaconStateMinBytes : Preset → Nat
  | .mainnet => 0x2901e8
  | .minimal => 0x1be8

/-- Fixed-region extent of the selected fork's `BeaconState` descriptor. -/
def beaconStateFixedBytes : Preset → Fork → Nat
  | .mainnet, .phase0 => 0x2901e8
  | .mainnet, .altair => 0x29c258
  | .mainnet, .bellatrix => 0x29c268
  | .mainnet, .capella | .mainnet, .deneb => 0x29c288
  | .mainnet, .electra => 0x29c2e8
  | .mainnet, .fulu => 0x29c4e8
  | .mainnet, .gloas => 0x2fd740
  | .minimal, .phase0 => 0x1be8
  | .minimal, .altair => 0x2858
  | .minimal, .bellatrix => 0x2868
  | .minimal, .capella | .minimal, .deneb => 0x2888
  | .minimal, .electra => 0x28e8
  | .minimal, .fulu => 0x2968
  | .minimal, .gloas => 0x3948

/-- The balances PartRef immediately follows the validators PartRef. -/
def balancesPartOffset (m : Memory) (a : Args) : Nat :=
  u64At m (a.state + validatorsOffset a.preset + 16)

/-- Size in bytes of one `Validator` record (`Validator__mem` in `include/types.inc`). -/
def validatorMemBytes : Nat := 128

/-- Byte offset of `Validator.effective_balance` within `Validator` (`80`). -/
def validatorEffectiveBalanceOffset : Nat := 80

/-- Byte offset of `Validator.activation_epoch` within `Validator` (`104`). -/
def validatorActivationEpochOffset : Nat := 104

/-- Byte offset of `Validator.exit_epoch` within `Validator` (`112`). -/
def validatorExitEpochOffset : Nat := 112

/-- Minimum total balance returned by `get_total_active_balance` (`EFFECTIVE_BALANCE_INCREMENT`). -/
def effectiveBalanceIncrement : Nat := 1000000000

theorem effectiveBalanceIncrement_eq (p : Preset) :
    (toEthLibPreset p).EFFECTIVE_BALANCE_INCREMENT.toNat = effectiveBalanceIncrement := by
  cases p <;> rfl

/-- Byte offset of the `validators` part within the `BeaconState` buffer. -/
def validatorsPartOffsetAt (p : Preset) (m : Memory) (state : Nat) : Nat :=
  u64At m (state + validatorsOffset p)

/-- Number of validators in `state.validators` (`PartRef.count`). -/
def validatorsCountAt (p : Preset) (m : Memory) (state : Nat) : Nat :=
  u64At m (state + validatorsCountOffset p)

def validatorsPartOffset (m : Memory) (a : Args) : Nat :=
  validatorsPartOffsetAt a.preset m a.state

def validatorsCount (m : Memory) (a : Args) : Nat :=
  validatorsCountAt a.preset m a.state

/-- Address of `state.validators[i]` in memory. -/
def validatorAddrAt (p : Preset) (m : Memory) (state : Nat) (i : Nat) : Nat :=
  state + validatorsPartOffsetAt p m state + validatorMemBytes * i

def validatorAddr (m : Memory) (a : Args) (i : Nat) : Nat :=
  validatorAddrAt a.preset m a.state i

/-- Read `state.validators[i].effective_balance` from memory. -/
def validatorEffectiveBalanceAt (p : Preset) (m : Memory) (state : Nat) (i : Nat) : Nat :=
  u64At m (validatorAddrAt p m state i + validatorEffectiveBalanceOffset)

def validatorEffectiveBalance (m : Memory) (a : Args) (i : Nat) : Nat :=
  validatorEffectiveBalanceAt a.preset m a.state i

/-- Read `state.validators[i].activation_epoch` from memory. -/
def validatorActivationEpochAt (p : Preset) (m : Memory) (state : Nat) (i : Nat) : Nat :=
  u64At m (validatorAddrAt p m state i + validatorActivationEpochOffset)

def validatorActivationEpoch (m : Memory) (a : Args) (i : Nat) : Nat :=
  validatorActivationEpochAt a.preset m a.state i

/-- Read `state.validators[i].exit_epoch` from memory. -/
def validatorExitEpochAt (p : Preset) (m : Memory) (state : Nat) (i : Nat) : Nat :=
  u64At m (validatorAddrAt p m state i + validatorExitEpochOffset)

def validatorExitEpoch (m : Memory) (a : Args) (i : Nat) : Nat :=
  validatorExitEpochAt a.preset m a.state i

/-- Size header of `scratch` (`*scratch`). -/
def scratchSize (m : Memory) (a : Args) : Nat :=
  u64At m a.scratch

/-- Required scratch capacity `S(1) = 8 + (24 + 8 * validatorsCount)` bytes. -/
def requiredScratchSize (m : Memory) (a : Args) : Nat :=
  32 + 8 * validatorsCount m a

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

/-- Current epoch computed from `state.slot`, matching `Lantern.Reference.GetCurrentEpoch.ref`. -/
def currentEpoch (m : Memory) (a : Args) : Nat :=
  ComputeEpochAtSlot.ref a.preset (u64At m (a.state + beaconStateSlotOffset))

theorem currentEpoch_eq_getCurrentEpoch (m : Memory) (a : Args) :
    currentEpoch m a = GetCurrentEpoch.ref a.preset m a.state :=
  rfl

theorem currentEpoch_lt (m : Memory) (a : Args) : currentEpoch m a < 2 ^ 64 :=
  GetCurrentEpoch.ref_lt a.preset m a.state

/-- Whether validator `i` is active in `currentEpoch m a`. -/
def isActiveAt (m : Memory) (a : Args) (i : Nat) : Bool :=
  let ep := currentEpoch m a
  decide (validatorActivationEpoch m a i ≤ ep ∧ ep < validatorExitEpoch m a i)

/-- Sum of `effective_balance` of active validators over indices `[idx, idx + rem)`. -/
def sumActiveBalancesRem (m : Memory) (a : Args) (rem idx : Nat) : Nat :=
  match rem with
  | 0 => 0
  | rem' + 1 =>
    (if isActiveAt m a idx then validatorEffectiveBalance m a idx else 0) +
      sumActiveBalancesRem m a rem' (idx + 1)

/-- Sum of `effective_balance` of all active validators in `state.validators`. -/
def sumActiveBalances (m : Memory) (a : Args) : Nat :=
  sumActiveBalancesRem m a (validatorsCount m a) 0

/-- Checked accumulation over the remaining entries, stopping at the first overflow. -/
def checkedSum (m : Memory) (a : Args) (idx acc : Nat) : Nat → Option Nat
  | 0 => some acc
  | rem + 1 =>
      let term := if isActiveAt m a idx then validatorEffectiveBalance m a idx else 0
      let next := acc + term
      if 2 ^ 64 ≤ next then none else checkedSum m a (idx + 1) next rem

theorem checkedSum_eq (m : Memory) (a : Args) (idx acc rem : Nat) (hacc : acc < 2 ^ 64) :
    checkedSum m a idx acc rem =
      if 2 ^ 64 ≤ acc + sumActiveBalancesRem m a rem idx then none
      else some (acc + sumActiveBalancesRem m a rem idx) := by
  induction rem generalizing idx acc with
  | zero =>
      simp [checkedSum, sumActiveBalancesRem, Nat.not_le_of_lt hacc]
  | succ rem ih =>
      rw [checkedSum, sumActiveBalancesRem]
      let term := if isActiveAt m a idx then validatorEffectiveBalance m a idx else 0
      by_cases h : 2 ^ 64 ≤ acc + term
      · have htotal : 2 ^ 64 ≤ acc + (term + sumActiveBalancesRem m a rem (idx + 1)) := by
          omega
        rw [ite_eq_left h, ite_eq_left htotal]
      · rw [ite_eq_right h, ih _ _ (Nat.lt_of_not_ge h), Nat.add_assoc]

/-- Number of validator records visited, including the first overflowing addition. -/
def checkedVisits (m : Memory) (a : Args) (idx acc : Nat) : Nat → Nat
  | 0 => 0
  | rem + 1 =>
      let next := acc + (if isActiveAt m a idx then validatorEffectiveBalance m a idx else 0)
      if 2 ^ 64 ≤ next then 1 else 1 + checkedVisits m a (idx + 1) next rem

theorem checkedVisits_le (m : Memory) (a : Args) (idx acc rem : Nat) :
    checkedVisits m a idx acc rem ≤ rem := by
  induction rem generalizing idx acc with
  | zero => exact Nat.le_refl 0
  | succ rem ih =>
      rw [checkedVisits]
      by_cases h : 2 ^ 64 ≤ acc + (if isActiveAt m a idx then validatorEffectiveBalance m a idx else 0)
      · rw [ite_eq_left h]
        omega
      · rw [ite_eq_right h]
        have := ih (idx + 1) (acc + (if isActiveAt m a idx then validatorEffectiveBalance m a idx else 0))
        omega

theorem checkedVisits_congr (m₁ m₂ : Memory) (a : Args) (idx acc rem : Nat)
    (active : ∀ i, idx ≤ i → i < idx + rem → isActiveAt m₁ a i = isActiveAt m₂ a i)
    (effective : ∀ i, idx ≤ i → i < idx + rem → validatorEffectiveBalance m₁ a i = validatorEffectiveBalance m₂ a i) :
    checkedVisits m₁ a idx acc rem = checkedVisits m₂ a idx acc rem := by
  induction rem generalizing idx acc with
  | zero => rfl
  | succ rem ih =>
      rw [checkedVisits, checkedVisits, active idx (by omega) (by omega), effective idx (by omega) (by omega)]
      rw [ih (idx + 1) _ (fun i h₁ h₂ => active i (by omega) (by omega))
          (fun i h₁ h₂ => effective i (by omega) (by omega))]

/-- Expected clamped total active balance: `max EFFECTIVE_BALANCE_INCREMENT sum`. -/
def expectedTotalActiveBalance (m : Memory) (a : Args) : Nat :=
  max effectiveBalanceIncrement (sumActiveBalances m a)

theorem sumActiveBalancesRem_eq_list_sum (m : Memory) (a : Args) :
    ∀ rem idx : Nat,
      sumActiveBalancesRem m a rem idx =
        ((List.range rem).map fun k =>
          if isActiveAt m a (idx + k) then validatorEffectiveBalance m a (idx + k) else 0).sum
  | 0, _ => rfl
  | rem + 1, idx => by
    have ih := sumActiveBalancesRem_eq_list_sum m a rem (idx + 1)
    simp only [sumActiveBalancesRem, ih, List.range_succ_eq_map, List.map_cons,
      List.sum_cons, Nat.add_zero]
    have htail :
        List.map (fun k => if isActiveAt m a (idx + 1 + k) then validatorEffectiveBalance m a (idx + 1 + k) else 0)
          (List.range rem) =
        List.map ((fun k => if isActiveAt m a (idx + k) then validatorEffectiveBalance m a (idx + k) else 0) ∘ Nat.succ)
          (List.range rem) := by
      apply List.map_congr_left
      intro k _
      simp only [Function.comp_apply]
      have hidx : idx + 1 + k = idx + Nat.succ k := by omega
      rw [hidx]
    rw [htail, List.map_map]

theorem sumActiveBalances_eq_list_sum (m : Memory) (a : Args) :
    sumActiveBalances m a =
      ((List.range (validatorsCount m a)).map fun i =>
        if isActiveAt m a i then validatorEffectiveBalance m a i else 0).sum := by
  simpa [sumActiveBalances] using sumActiveBalancesRem_eq_list_sum m a (validatorsCount m a) 0

private def validatorAt (p : Preset) (m : Memory) (state : Nat) (i : Nat) :
    EthLib.Consensus.Validator where
  pubkey := ⟨Vector.replicate 48 0⟩
  withdrawalCredentials := Vector.replicate 32 0
  effectiveBalance := UInt64.ofNat (validatorEffectiveBalanceAt p m state i)
  slashed := false
  activationEligibilityEpoch := 0
  activationEpoch := UInt64.ofNat (validatorActivationEpochAt p m state i)
  exitEpoch := UInt64.ofNat (validatorExitEpochAt p m state i)
  withdrawableEpoch := 0

/-- Construct an `EthLib.Consensus.BeaconState (toEthLibPreset p) .glamsterdam` from
memory at `state`, populating `slot` and `validators` from the `BeaconState` buffer. -/
def stateAt (p : Preset) (m : Memory) (state : Nat) :
    EthLib.Consensus.BeaconState (toEthLibPreset p) .glamsterdam where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := UInt64.ofNat (u64At m (state + beaconStateSlotOffset))
  forkVersions := ⟨Vector.replicate 4 0, Vector.replicate 4 0, 0⟩
  latestBlockHeader := ⟨0, 0, Vector.replicate 32 0, Vector.replicate 32 0, Vector.replicate 32 0⟩
  blockRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  stateRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  historicalRoots := ⟨#[], by simp⟩
  eth1Data := fun _ => ⟨Vector.replicate 32 0, 0, Vector.replicate 32 0⟩
  eth1DataVotes := fun _ => ⟨#[], by simp⟩
  eth1DepositIndex := fun _ => 0
  validators := .ofData
    (Array.ofFn fun i : Fin (validatorsCountAt p m state) => validatorAt p m state i.val)
    (by rfl)
  balances := ⟨#[], by rfl⟩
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
  nextWithdrawalValidatorIndex := fun _ => 0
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
  builderPendingPayments := fun _ => .ofVector (Vector.replicate _ EthLib.Consensus.BuilderPendingPayment.empty)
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

private theorem stateAt_validators (p : Preset) (m : Memory) (state : Nat) :
    (stateAt p m state).validators.data =
      Array.ofFn (fun i : Fin (validatorsCountAt p m state) => validatorAt p m state i.val) :=
  rfl

private theorem stateAt_validators_size (p : Preset) (m : Memory) (state : Nat) :
    (stateAt p m state).validators.data.size = validatorsCountAt p m state := by
  simp [stateAt_validators]

private theorem toEthLibPreset_eq (p : Preset) :
    toEthLibPreset p = ComputeEpochAtSlot.toEthLibPreset p := by
  cases p <;> rfl

private theorem getCurrentEpoch_stateAt (m : Memory) (a : Args) :
    (EthLib.Consensus.getCurrentEpoch (stateAt a.preset m a.state)).toNat = currentEpoch m a := by
  unfold currentEpoch ComputeEpochAtSlot.ref EthLib.Consensus.getCurrentEpoch
    EthLib.Consensus.computeEpochAtSlot
  simp only [stateAt]
  cases a.preset <;> rfl

attribute [irreducible] stateAt

private theorem isActiveValidator_stateAt (m : Memory) (a : Args) (i : Nat)
    (hi : i < validatorsCount m a) :
    EthLib.Consensus.isActiveValidator
      ((stateAt a.preset m a.state).validators.data[i]'(by rw [stateAt_validators_size]; exact hi))
      (EthLib.Consensus.getCurrentEpoch (stateAt a.preset m a.state)) =
    isActiveAt m a i := by
  unfold EthLib.Consensus.isActiveValidator isActiveAt
  simp only [stateAt_validators, Array.getElem_ofFn, validatorAt]
  have hAct : (UInt64.ofNat (validatorActivationEpochAt a.preset m a.state i)).toNat =
      validatorActivationEpoch m a i :=
    (UInt64.toNat_ofNat').trans (Nat.mod_eq_of_lt (u64At_lt m _))
  have hEx : (UInt64.ofNat (validatorExitEpochAt a.preset m a.state i)).toNat =
      validatorExitEpoch m a i :=
    (UInt64.toNat_ofNat').trans (Nat.mod_eq_of_lt (u64At_lt m _))
  have hEp : (EthLib.Consensus.getCurrentEpoch (stateAt a.preset m a.state)).toNat =
      currentEpoch m a :=
    getCurrentEpoch_stateAt m a
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, hAct, hEx, hEp, Bool.decide_and]

private theorem zipIdx_filterMap_getElem {α : Type} (p : α → Bool) (q : Nat → Bool) :
    ∀ (l : List α) (k : Nat),
      (∀ i (hi : i < l.length), p l[i] = q (k + i)) →
      ((l.zipIdx k).filterMap fun (v, pos) => if p v then some pos else none) =
      ((List.range l.length).map (k + ·)).filter q
  | [], _, _ => rfl
  | x :: xs, k, h => by
    have hx : p x = q k := by simpa using h 0 (Nat.zero_lt_succ _)
    have hxs : ∀ i (hi : i < xs.length), p xs[i] = q (k + 1 + i) := by
      intro i hi
      have h1 := h (i + 1) (Nat.succ_lt_succ hi)
      have hk : k + (i + 1) = k + 1 + i := by omega
      simpa [hk] using h1
    have ih := zipIdx_filterMap_getElem p q xs (k + 1) hxs
    simp only [List.zipIdx_cons, List.length_cons, List.range_succ_eq_map,
      List.map_cons, List.map_map, Nat.add_zero, List.filterMap_cons, List.filter_cons]
    have hmap : List.map ((k + ·) ∘ Nat.succ) (List.range xs.length) =
        List.map (k + 1 + ·) (List.range xs.length) := by
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply]
      omega
    rw [hmap, hx]
    cases hq : q k <;> simp [ih]

private theorem filterMap_active_eq (m : Memory) (a : Args) :
    let vs := (stateAt a.preset m a.state).validators.data.toList
    let ep := EthLib.Consensus.getCurrentEpoch (stateAt a.preset m a.state)
    (vs.zipIdx.filterMap fun (v, pos) =>
      if EthLib.Consensus.isActiveValidator v ep then some pos else none) =
    (List.range (validatorsCount m a)).filter (isActiveAt m a) := by
  intro vs ep
  have hlen : vs.length = validatorsCount m a := by
    simp [vs, stateAt_validators]; rfl
  have hzip := zipIdx_filterMap_getElem
    (fun v => EthLib.Consensus.isActiveValidator v ep)
    (isActiveAt m a) vs 0 (fun i hi => by
      have hi' : i < validatorsCount m a := by omega
      have : vs[i] = (stateAt a.preset m a.state).validators.data[i]'(by rw [stateAt_validators_size]; exact hi') := rfl
      rw [this, Nat.zero_add]
      exact isActiveValidator_stateAt m a i hi')
  simpa [hlen] using hzip

private theorem mapM_ofNatChecked_lt (l : List Nat) (hl : ∀ x ∈ l, x < 2 ^ 64) :
    l.mapM EthLib.Base.Uint64.ofNatChecked = .ok (l.map UInt64.ofNat) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx : x < 2 ^ 64 := hl x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y < 2 ^ 64 := fun y hy => hl y (List.mem_cons_of_mem x hy)
    have hof : EthLib.Base.Uint64.ofNatChecked x = .ok (UInt64.ofNat x) := by
      unfold EthLib.Base.Uint64.ofNatChecked EthLib.Base.Uint64.ofNat?
      rw [dite_eq_left hx]
      apply congrArg Except.ok
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hx]
      rfl
    simp only [List.mapM_cons, hof, ih hxs]
    rfl

private def sumMarkedLoop (validators : Array EthLib.Consensus.Validator)
    (marked : Array Bool) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc =>
    let cur := sumMarkedLoop validators marked i acc
    if h1 : i < validators.size then
      if h2 : i < marked.size then
        if marked[i] then cur + validators[i].effectiveBalance.toNat else cur
      else cur
    else cur

private theorem foldl_take_eq_sumMarkedLoop (validators : Array EthLib.Consensus.Validator)
    (marked : Array Bool) (n : Nat) (hn : n ≤ min validators.size marked.size) :
    ((validators.zip marked).toList.take n).foldl
      (fun sum (v, mk) => if mk then sum + v.effectiveBalance.toNat else sum) 0 =
      sumMarkedLoop validators marked n 0 := by
  induction n with
  | zero => rfl
  | succ i ih =>
    have hi1 : i < validators.size := by omega
    have hi2 : i < marked.size := by omega
    have hi_zip : i < (validators.zip marked).toList.length := by simp; omega
    rw [List.take_succ_eq_append_getElem hi_zip, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ih (by omega)]
    simp only [Array.getElem_toList, Array.getElem_zip, sumMarkedLoop, hi1, hi2, ↓reduceDIte]

private theorem sumMarked_eq_sumMarkedLoop (validators : Array EthLib.Consensus.Validator)
    (marked : Array Bool) (hsz : validators.size = marked.size) :
    EthLib.Consensus.sumMarked validators marked = sumMarkedLoop validators marked validators.size 0 := by
  unfold EthLib.Consensus.sumMarked
  rw [← Array.foldl_toList]
  have htake : (validators.zip marked).toList.take validators.size = (validators.zip marked).toList := by
    apply List.take_of_length_le
    simp [hsz]
  rw [← htake]
  exact foldl_take_eq_sumMarkedLoop validators marked validators.size (by omega)

private theorem sumMarkedLoop_replicate_false (validators : Array EthLib.Consensus.Validator)
    (n m : Nat) :
    ∀ k, sumMarkedLoop validators (Array.replicate n false) k m = m
  | 0 => rfl
  | i + 1 => by
    have ih := sumMarkedLoop_replicate_false validators n m i
    simp only [sumMarkedLoop, ih]
    by_cases h1 : i < validators.size
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : i < (Array.replicate n false).size <;> simp
    · simp [h1]

private theorem sumMarkedLoop_set_true (validators : Array EthLib.Consensus.Validator)
    (marked : Array Bool) (k : Nat) (hk1 : k < validators.size) (hk2 : k < marked.size)
    (hfalse : marked[k] = false) :
    ∀ n acc,
      sumMarkedLoop validators (marked.set k true) n acc =
        sumMarkedLoop validators marked n acc +
          if k < n then validators[k].effectiveBalance.toNat else 0
  | 0, acc => by simp [sumMarkedLoop]
  | i + 1, acc => by
    have ih := sumMarkedLoop_set_true validators marked k hk1 hk2 hfalse i acc
    simp only [sumMarkedLoop, ih, Array.size_set]
    by_cases hki : k = i
    · subst hki
      simp only [hk1, hk2, ↓reduceDIte, Array.getElem_set_self, ↓reduceIte, hfalse,
        Bool.false_eq_true, Nat.lt_succ_self, Nat.lt_irrefl]
      omega
    · have hkn : (k < i + 1) ↔ (k < i) := by omega
      simp only [hkn]
      by_cases h1 : i < validators.size
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : i < marked.size
        · simp only [h2, ↓reduceDIte]
          rw [Array.getElem_set_ne hk2 h2 hki]
          by_cases hm : marked[i] = true
          · simp only [hm, ↓reduceIte]; omega
          · have hmf : marked[i] = false := Bool.eq_false_iff.mpr hm
            simp only [hmf, Bool.false_eq_true, ↓reduceIte]
        · simp only [h2, ↓reduceDIte]
      · simp only [h1, ↓reduceDIte]

private theorem foldl_mark_sum (validators : Array EthLib.Consensus.Validator) :
    ∀ (indices : List EthLib.Consensus.ValidatorIndex) (marked : Array Bool),
      marked.size = validators.size →
      (∀ idx ∈ indices, idx.toNat < validators.size) →
      (indices.map (·.toNat)).Nodup →
      (∀ idx ∈ indices, ∀ (h : idx.toNat < marked.size), marked[idx.toNat] = false) →
      EthLib.Consensus.sumMarked validators
        (indices.foldl (fun mk idx => mk.setIfInBounds idx.toNat true) marked) =
        EthLib.Consensus.sumMarked validators marked +
          (indices.map fun idx =>
            if h : idx.toNat < validators.size then validators[idx.toNat].effectiveBalance.toNat else 0).sum
  | [], marked, _, _, _, _ => by simp
  | idx :: rest, marked, hmsz, hbounds, hnodup, hfresh => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hidx_lt : idx.toNat < validators.size := hbounds idx List.mem_cons_self
    have hidx_mk : idx.toNat < marked.size := hmsz ▸ hidx_lt
    have hset : marked.setIfInBounds idx.toNat true = marked.set idx.toNat true := by
      simp [Array.setIfInBounds, hidx_mk]
    rw [hset]
    have hnodup' : idx.toNat ∉ rest.map (·.toNat) ∧ (rest.map (·.toNat)).Nodup :=
      List.nodup_cons.mp hnodup
    have hbounds' : ∀ y ∈ rest, y.toNat < validators.size :=
      fun y hy => hbounds y (List.mem_cons_of_mem idx hy)
    have hsz' : (marked.set idx.toNat true).size = validators.size := by
      simpa [Array.size_set] using hmsz
    have hfresh' : ∀ y ∈ rest, ∀ (h : y.toNat < (marked.set idx.toNat true).size),
        (marked.set idx.toNat true)[y.toNat] = false := by
      intro y hy hy'
      have hne : idx.toNat ≠ y.toNat := fun heq =>
        hnodup'.1 (List.mem_map.mpr ⟨y, hy, heq.symm⟩)
      have hymk : y.toNat < marked.size := by simpa [Array.size_set] using hy'
      rw [Array.getElem_set_ne hidx_mk hymk hne]
      exact hfresh y (List.mem_cons_of_mem idx hy) hymk
    rw [foldl_mark_sum validators rest (marked.set idx.toNat true) hsz' hbounds' hnodup'.2 hfresh']
    rw [sumMarked_eq_sumMarkedLoop validators (marked.set idx.toNat true) hsz'.symm]
    rw [sumMarked_eq_sumMarkedLoop validators marked hmsz.symm]
    have hfalse : marked[idx.toNat] = false := hfresh idx List.mem_cons_self hidx_mk
    rw [sumMarkedLoop_set_true validators marked idx.toNat hidx_lt hidx_mk hfalse validators.size 0]
    simp only [hidx_lt, ↓reduceIte, ↓reduceDIte]
    omega

private theorem range_filter_sum_eq (n : Nat) (p : Nat → Bool) (f : Nat → Nat) :
    ((List.range n).filter p |>.map f).sum =
      ((List.range n).map fun i => if p i then f i else 0).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih]
    cases hp : p n <;> simp [hp]

/-- EthLib accessor call evaluated on `stateAt a.preset m a.state`. -/
def ethLibTotalActiveBalance (p : Preset) (m : Memory) (state : Nat) :
    Except EthLib.Consensus.AccessorError EthLib.Consensus.Gwei :=
  EthLib.Consensus.getTotalActiveBalance (stateAt p m state)

/-- Equivalence theorem connecting `expectedTotalActiveBalance` to
`EthLib.Consensus.getTotalActiveBalance (stateAt a.preset m a.state)`. -/
theorem getTotalActiveBalance_eq (m : Memory) (a : Args) :
    EthLib.Consensus.getTotalActiveBalance (stateAt a.preset m a.state) =
      if 2 ^ 64 ≤ sumActiveBalances m a then .error (.balanceOverflow (sumActiveBalances m a))
      else .ok (UInt64.ofNat (expectedTotalActiveBalance m a)) := by
  have hvc_lt : validatorsCount m a < 2 ^ 64 := u64At_lt m _
  have hact : EthLib.Consensus.getActiveValidatorIndicesChecked (stateAt a.preset m a.state)
      (EthLib.Consensus.getCurrentEpoch (stateAt a.preset m a.state)) =
      .ok (((List.range (validatorsCount m a)).filter (isActiveAt m a)).map UInt64.ofNat) := by
    unfold EthLib.Consensus.getActiveValidatorIndicesChecked EthLib.Consensus.liftArith
    rw [filterMap_active_eq m a]
    have hlt64 : ∀ x ∈ (List.range (validatorsCount m a)).filter (isActiveAt m a), x < 2 ^ 64 := by
      intro x hx
      rw [List.mem_filter, List.mem_range] at hx
      exact Nat.lt_trans hx.1 hvc_lt
    rw [mapM_ofNatChecked_lt _ hlt64]
    rfl
  let active := ((List.range (validatorsCount m a)).filter (isActiveAt m a)).map UInt64.ofNat
  have hbounds : ∀ idx ∈ active, idx.toNat < (stateAt a.preset m a.state).validators.data.size := by
    intro idx hidx
    simp only [active, List.mem_map, List.mem_filter, List.mem_range] at hidx
    rcases hidx with ⟨i, ⟨hi, _⟩, rfl⟩
    have hi_lt : i < 2 ^ 64 := Nat.lt_trans hi hvc_lt
    rw [stateAt_validators_size, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hi_lt]
    exact hi
  have hfind : active.find? ((stateAt a.preset m a.state).validators.data.size ≤ ·.toNat) = none := by
    rw [List.find?_eq_none]
    intro idx hidx
    simp only [decide_eq_true_eq, Nat.not_le]
    exact hbounds idx hidx
  have hnodup : (active.map (·.toNat)).Nodup := by
    have hmap : active.map (·.toNat) = (List.range (validatorsCount m a)).filter (isActiveAt m a) := by
      simp only [active, List.map_map]
      have hid : ∀ x ∈ (List.range (validatorsCount m a)).filter (isActiveAt m a),
          ((fun y : UInt64 => y.toNat) ∘ UInt64.ofNat) x = x := by
        intro x hx
        rw [List.mem_filter, List.mem_range] at hx
        have hx_lt : x < 2 ^ 64 := Nat.lt_trans hx.1 hvc_lt
        exact (UInt64.toNat_ofNat').trans (Nat.mod_eq_of_lt hx_lt)
      exact (List.map_congr_left hid).trans (List.map_id _)
    rw [hmap]
    exact List.nodup_range.filter _
  have hsumMarked :
      EthLib.Consensus.sumMarked (stateAt a.preset m a.state).validators.data
        (EthLib.Consensus.markIndices (stateAt a.preset m a.state).validators.data.size active) =
        sumActiveBalances m a := by
    unfold EthLib.Consensus.markIndices
    have hsz := Array.size_replicate (n := (stateAt a.preset m a.state).validators.data.size) (v := false)
    rw [foldl_mark_sum (stateAt a.preset m a.state).validators.data active _ hsz hbounds hnodup
      (fun idx _ h => by simp)]
    rw [sumMarked_eq_sumMarkedLoop _ _ hsz.symm, sumMarkedLoop_replicate_false, Nat.zero_add]
    rw [sumActiveBalances_eq_list_sum, ← range_filter_sum_eq]
    simp only [active, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    rw [List.mem_filter, List.mem_range] at hi
    have hi_lt : i < 2 ^ 64 := Nat.lt_trans hi.1 hvc_lt
    have hi_sz : (UInt64.ofNat i).toNat < (stateAt a.preset m a.state).validators.data.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hi_lt, stateAt_validators_size]
      exact hi.1
    simp only [Function.comp_apply, hi_sz, ↓reduceDIte]
    rw [stateAt_validators_size] at hi_sz
    simp only [stateAt_validators, Array.getElem_ofFn, validatorAt]
    have hto_i : (UInt64.ofNat i).toNat = i := (UInt64.toNat_ofNat').trans (Nat.mod_eq_of_lt hi_lt)
    rw [hto_i]
    exact (UInt64.toNat_ofNat').trans (Nat.mod_eq_of_lt (u64At_lt m _))
  unfold EthLib.Consensus.getTotalActiveBalance
  change (EthLib.Consensus.getActiveValidatorIndicesChecked (stateAt a.preset m a.state)
      (EthLib.Consensus.getCurrentEpoch (stateAt a.preset m a.state)) >>= fun active =>
    EthLib.Consensus.getTotalBalance (stateAt a.preset m a.state) active) = _
  rw [hact]
  dsimp only [Bind.bind, Except.bind, EthLib.Consensus.getTotalBalance]
  rw [hfind, hsumMarked]
  by_cases hnoOv : sumActiveBalances m a < 2 ^ 64
  · have hnot : ¬ (2 ^ 64 ≤ sumActiveBalances m a) := Nat.not_le_of_lt hnoOv
    rw [ite_eq_right hnot, ite_eq_right hnot]
    dsimp only [Pure.pure, Except.pure]
    apply congrArg Except.ok
    apply UInt64.toNat_inj.mp
    have hto : (sumActiveBalances m a).toUInt64.toNat = sumActiveBalances m a :=
      (UInt64.toNat_ofNat').trans (Nat.mod_eq_of_lt hnoOv)
    have hmax : (max (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT
        (sumActiveBalances m a).toUInt64).toNat =
        max (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT.toNat
          (sumActiveBalances m a).toUInt64.toNat := by
      by_cases hle : (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT ≤ (sumActiveBalances m a).toUInt64
      · have hle' : (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT.toNat ≤
            (sumActiveBalances m a).toUInt64.toNat := UInt64.le_iff_toNat_le.mp hle
        have h1 : max (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT (sumActiveBalances m a).toUInt64 =
            (sumActiveBalances m a).toUInt64 := by
          change (if (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT ≤ (sumActiveBalances m a).toUInt64
              then (sumActiveBalances m a).toUInt64
              else (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT) = _
          rw [ite_eq_left hle]
        have h2 : max (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT.toNat
            (sumActiveBalances m a).toUInt64.toNat =
            (sumActiveBalances m a).toUInt64.toNat := Nat.max_eq_right hle'
        rw [h1, h2]
      · have hlt' : (sumActiveBalances m a).toUInt64.toNat <
            (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT.toNat := by
          have : ¬ (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT.toNat ≤
              (sumActiveBalances m a).toUInt64.toNat := fun h => hle (UInt64.le_iff_toNat_le.mpr h)
          omega
        have h1 : max (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT (sumActiveBalances m a).toUInt64 =
            (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT := by
          change (if (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT ≤ (sumActiveBalances m a).toUInt64
              then (sumActiveBalances m a).toUInt64
              else (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT) = _
          rw [ite_eq_right hle]
        have h2 : max (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT.toNat
            (sumActiveBalances m a).toUInt64.toNat =
            (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT.toNat := Nat.max_eq_left (Nat.le_of_lt hlt')
        rw [h1, h2]
    rw [hmax, effectiveBalanceIncrement_eq, hto]
    have hexp_lt : expectedTotalActiveBalance m a < 2 ^ 64 := by
      unfold expectedTotalActiveBalance effectiveBalanceIncrement
      omega
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hexp_lt]
    rfl
  · have hOv : 2 ^ 64 ≤ sumActiveBalances m a := Nat.le_of_not_gt hnoOv
    simp only [hOv, ite_true]
    rfl

theorem ethLibTotalActiveBalance_overflow (m : Memory) (a : Args)
    (hOv : 2 ^ 64 ≤ sumActiveBalances m a) :
    ethLibTotalActiveBalance a.preset m a.state =
      .error (.balanceOverflow (sumActiveBalances m a)) := by
  unfold ethLibTotalActiveBalance
  rw [getTotalActiveBalance_eq, ite_eq_left hOv]

theorem ethLibTotalActiveBalance_eq_getTotalActiveBalance (m : Memory) (a : Args)
    (hnoOv : sumActiveBalances m a < 2 ^ 64) :
    ethLibTotalActiveBalance a.preset m a.state =
      .ok (UInt64.ofNat (expectedTotalActiveBalance m a)) :=
  by
    unfold ethLibTotalActiveBalance
    rw [getTotalActiveBalance_eq, ite_eq_right (Nat.not_le_of_lt hnoOv)]

attribute [irreducible] ethLibTotalActiveBalance

theorem expectedTotalActiveBalance_lt (m : Memory) (a : Args) (hnoOv : sumActiveBalances m a < 2 ^ 64) :
    expectedTotalActiveBalance m a < 2 ^ 64 := by
  unfold expectedTotalActiveBalance effectiveBalanceIncrement
  omega

/-- The caller supplies the accessible extents independently of the size fields. The
validator entries fit before the next part, and both writable argument spans
are fully separate from the state and from each other. -/
def layout (m : Memory) (a : Args) : Prop :=
  a.stateBytes = u64At m a.state ∧
  Fits a.state a.stateBytes ∧
  beaconStateFixedBytes a.preset a.fork ≤ validatorsPartOffset m a ∧
  validatorsCount m a ≤ (toEthLibPreset a.preset).VALIDATOR_REGISTRY_LIMIT.toNat ∧
  validatorsPartOffset m a + validatorMemBytes * validatorsCount m a ≤ balancesPartOffset m a ∧
  balancesPartOffset m a % 8 = 0 ∧
  balancesPartOffset m a ≤ a.stateBytes ∧
  a.scratchBytes = scratchSize m a ∧
  Apart a.out 8 a.state a.stateBytes ∧
  Apart a.scratch a.scratchBytes a.state a.stateBytes ∧
  Apart a.out 8 a.scratch a.scratchBytes

/-- The complete accessible spans, including unused room. -/
def argumentByte (a : Args) (p : Address) : Prop :=
  Within a.state a.stateBytes p ∨ Within a.scratch a.scratchBytes p ∨ Within a.out 8 p

/-- Caller must:
- `state` is an 8-byte aligned, non-wrapping `BeaconState` buffer of at least
  `beaconStateMinBytes a.preset` bytes.
- `state.validators` `PartRef` points to an 8-byte aligned, non-wrapping `Validator`
  array (`128 * validatorsCount` bytes) after the fixed part.
- `scratch` is an 8-byte aligned, non-wrapping `Scratch` buffer (`8 ≤ scratch.size`).
- `out` is an 8-byte aligned, non-wrapping 8-byte `u64` output buffer.
- `state`, `state.validators`, `scratch`, and `out` are mutually byte-disjoint.
- The independently established extents match their headers and satisfy `layout`. -/
def entry (m : Memory) (a : Args) : Prop :=
  a.state % 8 = 0 ∧ Fits a.state (beaconStateMinBytes a.preset) ∧
  beaconStateMinBytes a.preset ≤ validatorsPartOffset m a ∧
  validatorsPartOffset m a % 8 = 0 ∧
  Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) ∧
  ScratchBuffer m a.scratch ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧
  Apart a.out 8 a.state (beaconStateMinBytes a.preset) ∧
  Apart a.out 8 (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) ∧
  Apart a.out 8 a.scratch (scratchSize m a) ∧
  Apart a.scratch (scratchSize m a) a.state (beaconStateMinBytes a.preset) ∧
  Apart a.scratch (scratchSize m a) (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) ∧
  layout m a

/-- Declared readable footprint: the `state` fixed prefix, `state.validators` array,
and `scratch`'s 8-byte `size` header. -/
def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state (beaconStateMinBytes a.preset) p ∨
  Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) p ∨
  Within a.scratch 8 p

/-- Declared writable footprint: the 8-byte `out` buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

/-- Sufficient scratch capacity: `scratch.size ≥ S(1) = 32 + 8 * state.validators.count`. -/
def sufficient (m : Memory) (a : Args) : Prop :=
  requiredScratchSize m a ≤ scratchSize m a

def preservesOutput (m m' : Memory) (a : Args) : Prop :=
  ∀ p, Within a.out 8 p → m' p = m p

/-- Reference behaviour matching `EthLib.Consensus.getTotalActiveBalance` and
`docs/reference/helpers.md`:
- If the scratch capacity is insufficient, return `LANTERN_BUFFER_TOO_SMALL` (`1`).
- Otherwise, if EthLib reports balance overflow, return `LANTERN_INVALID_OVERFLOW` (`4`).
- Otherwise write the EthLib balance to `out` and return `LANTERN_OK` (`0`).
  Both errors preserve all eight output bytes. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  if scratchSize m a < requiredScratchSize m a then
    status = Status.BUFFER_TOO_SMALL ∧ preservesOutput m m' a
  else if 2 ^ 64 ≤ sumActiveBalances m a then
    status = Status.INVALID_OVERFLOW ∧ preservesOutput m m' a ∧
    ethLibTotalActiveBalance a.preset m a.state =
      .error (.balanceOverflow (sumActiveBalances m a))
  else
    status = Status.OK ∧
    ∃ outVal,
      ethLibTotalActiveBalance a.preset m a.state = .ok outVal ∧
      HoldsU64 m' a.out outVal.toNat

theorem result_tooSmall {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hsmall : scratchSize m a < requiredScratchSize m a) :
    result m a status m' ↔ status = Status.BUFFER_TOO_SMALL ∧ preservesOutput m m' a := by
  unfold result
  simp [hsmall]

theorem result_ok {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hlarge : requiredScratchSize m a ≤ scratchSize m a)
    (hnoOv : sumActiveBalances m a < 2 ^ 64) :
    result m a status m' ↔
      status = Status.OK ∧
      ∃ outVal,
        ethLibTotalActiveBalance a.preset m a.state = .ok outVal ∧
        HoldsU64 m' a.out outVal.toNat := by
  unfold result
  have hnot : ¬ (scratchSize m a < requiredScratchSize m a) := Nat.not_lt.mpr hlarge
  simp [hnot, Nat.not_le_of_lt hnoOv]

theorem result_overflow {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hlarge : requiredScratchSize m a ≤ scratchSize m a)
    (hOv : 2 ^ 64 ≤ sumActiveBalances m a) :
    result m a status m' ↔ status = Status.INVALID_OVERFLOW ∧ preservesOutput m m' a := by
  simp [result, Nat.not_lt.mpr hlarge, hOv, ethLibTotalActiveBalance_overflow m a hOv]

/-- Documented peak stack bound per ISA (`docs/reference/helpers.md`, including callees). -/
def stackBytes : Isa → Nat
  | .x86_64 => 120
  | .arm64 => 64
  | .riscv64 => 128

/-- Function contract for `lantern_get_total_active_balance` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_get_total_active_balance"
  entry := entry
  readable := readable
  writable := writable
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result := result
  sufficient := sufficient
  secret _ _ _ := False
  callees := ["lantern_get_current_epoch", "lantern_compute_epoch_at_slot"]
  effects _ _ _ effs := effs = []
  stackBound isa _ _ := stackBytes isa

set_option linter.constructorNameAsVariable false in
theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status m' _ hs hres
  dsimp only [spec, sufficient] at hs
  dsimp only [spec, result] at hres
  rw [ite_eq_right (Nat.not_lt.mpr hs)] at hres
  split at hres
  · intro hFailure
    exact (show Status.INVALID_OVERFLOW ≠ Status.BUFFER_TOO_SMALL by decide) (hres.1.symm.trans hFailure)
  · intro hFailure
    exact (show Status.OK ≠ Status.BUFFER_TOO_SMALL by decide) (hres.1.symm.trans hFailure)

end Lantern.Reference.GetTotalActiveBalance
