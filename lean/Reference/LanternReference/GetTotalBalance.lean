import EthLib.Consensus.Accessors
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_get_total_balance` (`docs/reference/helpers.md`,
`EthLib.Consensus.getTotalBalance`).

Role: L1. Leaf function (`phase0..gloas` × `mainnet`/`minimal`). Status `LANTERN_OK` (0) always.
Arguments: `(state, indices, out)` where `state` points to a `BeaconState` buffer,
`indices` points to an `IndexList` buffer of distinct validator indices below
`state.validators.count`, and `out` points to an 8-byte `u64` output buffer.
-/
namespace Lantern.Reference.GetTotalBalance

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- ABI and preset arguments of `lantern_get_total_balance(state, indices, out)`. -/
structure Args where
  preset : Preset
  state : Nat
  indices : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Pointer arguments in core ABI order (`state`, `indices`, `out`). -/
def argsList (a : Args) : List Nat := [a.state, a.indices, a.out]

/-- Map `Lantern.Models.Preset` to `EthLib.Consensus.Preset`. -/
def toEthLibPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => EthLib.Consensus.Preset.mainnet
  | .minimal => EthLib.Consensus.Preset.minimal

/-- Byte offset of `BeaconState.validators` `PartRef` (`BeaconState_validators` in
`include/lantern.inc`), invariant across all 8 forks (`phase0`..`gloas`) and
parameterized by preset. -/
def validatorsOffset : Preset → Nat
  | .mainnet => 0x80128
  | .minimal => 0x1128

/-- Byte offset of `BeaconState.validators.count` (`validatorsOffset + 8`). -/
def validatorsCountOffset (p : Preset) : Nat :=
  validatorsOffset p + 8

/-- Minimum fixed-part byte size of a valid `BeaconState` (`phase0` fixed size,
covering `BeaconState.validators` `PartRef`). -/
def beaconStateMinBytes : Preset → Nat
  | .mainnet => 0x2901e8
  | .minimal => 0x1be8

/-- Size in bytes of one `Validator` record (`Validator__mem` in `include/types.inc`). -/
def validatorMemBytes : Nat := 128

/-- Byte offset of `Validator.effective_balance` within `Validator` (`80`). -/
def validatorEffectiveBalanceOffset : Nat := 80

/-- Byte offset of `IndexList.count` (`LIST_COUNT` in `include/lantern.inc`). -/
def indexListCountOffset : Nat := 16

/-- Byte offset of `IndexList` entries (`LIST_FIXED` in `include/lantern.inc`). -/
def indexListFixedOffset : Nat := 24

/-- Minimum total balance returned by `get_total_balance` (`EFFECTIVE_BALANCE_INCREMENT`). -/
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

/-- Number of entries in `indices` (`IndexList.count`). -/
def indicesCount (m : Memory) (a : Args) : Nat :=
  u64At m (a.indices + indexListCountOffset)

/-- Address of `indices[k]` in memory. -/
def indexAddr (a : Args) (k : Nat) : Nat :=
  a.indices + indexListFixedOffset + 8 * k

/-- Read `indices[k]` from memory. -/
def indexAt (m : Memory) (a : Args) (k : Nat) : Nat :=
  u64At m (indexAddr a k)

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

/-- Recursive loop sum of effective balances over `rem` remaining indices starting at `idx`. -/
def sumBalancesRem (m : Memory) (a : Args) (idx : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | rem + 1, acc =>
    sumBalancesRem m a (idx + 1) rem (acc + validatorEffectiveBalance m a (indexAt m a idx))

/-- Total sum of effective balances of `indices`. -/
def sumBalances (m : Memory) (a : Args) : Nat :=
  sumBalancesRem m a 0 (indicesCount m a) 0

/-- Expected `get_total_balance` result (`max EFFECTIVE_BALANCE_INCREMENT sum`). -/
def expectedTotalBalance (m : Memory) (a : Args) : Nat :=
  max effectiveBalanceIncrement (sumBalances m a)

theorem sumBalancesRem_acc (m : Memory) (a : Args) :
    ∀ rem idx acc, sumBalancesRem m a idx rem acc = acc + sumBalancesRem m a idx rem 0
  | 0, _, _ => by simp [sumBalancesRem]
  | rem + 1, idx, acc => by
    simp only [sumBalancesRem]
    rw [sumBalancesRem_acc m a rem (idx + 1) (acc + validatorEffectiveBalance m a (indexAt m a idx))]
    rw [sumBalancesRem_acc m a rem (idx + 1) (0 + validatorEffectiveBalance m a (indexAt m a idx))]
    omega

theorem sumBalancesRem_eq_list_sum (m : Memory) (a : Args) :
    ∀ rem idx,
      sumBalancesRem m a idx rem 0 =
        ((List.range rem).map fun k => validatorEffectiveBalance m a (indexAt m a (idx + k))).sum
  | 0, _ => by simp [sumBalancesRem]
  | rem + 1, idx => by
    simp only [sumBalancesRem, Nat.zero_add]
    rw [sumBalancesRem_acc]
    rw [sumBalancesRem_eq_list_sum m a rem (idx + 1)]
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, Nat.add_zero]
    have htail :
        (List.map (fun k => validatorEffectiveBalance m a (indexAt m a (idx + 1 + k)))
          (List.range rem)) =
        (List.map (fun k => validatorEffectiveBalance m a (indexAt m a (idx + (k + 1))))
          (List.range rem)) := by
      apply List.map_congr_left
      intro k _
      have hadd : idx + 1 + k = idx + (k + 1) := by omega
      rw [hadd]
    rw [List.map_map]
    change validatorEffectiveBalance m a (indexAt m a idx) +
        (List.map (fun k => validatorEffectiveBalance m a (indexAt m a (idx + 1 + k)))
          (List.range rem)).sum =
      validatorEffectiveBalance m a (indexAt m a (idx + 0)) +
        (List.map ((fun k => validatorEffectiveBalance m a (indexAt m a (idx + k))) ∘ Nat.succ)
          (List.range rem)).sum
    rw [htail, Nat.add_zero]
    rfl

theorem sumBalances_eq_list_sum (m : Memory) (a : Args) :
    sumBalances m a =
      ((List.range (indicesCount m a)).map fun k =>
        validatorEffectiveBalance m a (indexAt m a k)).sum := by
  simpa [sumBalances] using sumBalancesRem_eq_list_sum m a (indicesCount m a) 0

private def validatorAt (p : Preset) (m : Memory) (state : Nat) (i : Nat) :
    EthLib.Consensus.Validator where
  pubkey := ⟨Vector.replicate 48 0⟩
  withdrawalCredentials := Vector.replicate 32 0
  effectiveBalance := UInt64.ofNat (validatorEffectiveBalanceAt p m state i)
  slashed := false
  activationEligibilityEpoch := 0
  activationEpoch := 0
  exitEpoch := 0
  withdrawableEpoch := 0

/-- Construct an `EthLib.Consensus.BeaconState (toEthLibPreset p) .glamsterdam` from
memory at `state`, populating `validators` from the `validators` `PartRef`. -/
def stateAt (p : Preset) (m : Memory) (state : Nat) :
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

/-- Construct `EthLib.Consensus.ValidatorIndex` list from `indices`. -/
def indicesAt (m : Memory) (a : Args) : List EthLib.Consensus.ValidatorIndex :=
  (List.range (indicesCount m a)).map fun k => UInt64.ofNat (indexAt m a k)

private theorem stateAt_validators (p : Preset) (m : Memory) (state : Nat) :
    (stateAt p m state).validators.data =
      Array.ofFn (fun i : Fin (validatorsCountAt p m state) => validatorAt p m state i.val) :=
  rfl

private theorem stateAt_validators_eff (p : Preset) (m : Memory) (state : Nat)
    (i : Nat) (hi : i < (stateAt p m state).validators.data.size) :
    (stateAt p m state).validators.data[i].effectiveBalance.toNat =
      validatorEffectiveBalanceAt p m state i := by
  simp only [stateAt_validators, Array.getElem_ofFn]
  dsimp only [validatorAt]
  exact UInt64.toNat_ofNat_of_lt' (u64At_lt m _)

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
    have hi_zip : i < (validators.zip marked).toList.length := by
      simp; omega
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
      by_cases h2 : i < (Array.replicate n false).size
      · simp
      · simp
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
    have hmsz' : (marked.set idx.toNat true).size = validators.size := by
      simp [hmsz]
    have hbounds' : ∀ idx' ∈ rest, idx'.toNat < validators.size := fun idx' h =>
      hbounds idx' (List.mem_cons_of_mem _ h)
    have hnodup' : (rest.map (·.toNat)).Nodup := (List.nodup_cons.mp hnodup).2
    have hne_head : ∀ idx' ∈ rest, idx.toNat ≠ idx'.toNat := by
      intro idx' hmem heq
      have hmem_map : idx.toNat ∈ rest.map (·.toNat) := List.mem_map.mpr ⟨idx', hmem, heq.symm⟩
      exact (List.nodup_cons.mp hnodup).1 hmem_map
    have hfresh' : ∀ idx' ∈ rest, ∀ (h : idx'.toNat < (marked.set idx.toNat true).size),
        (marked.set idx.toNat true)[idx'.toNat] = false := by
      intro idx' hmem hlt
      have hlt_mk : idx'.toNat < marked.size := by simpa using hlt
      rw [Array.getElem_set_ne hidx_mk hlt_mk (hne_head idx' hmem)]
      exact hfresh idx' (List.mem_cons_of_mem _ hmem) hlt_mk
    rw [foldl_mark_sum validators rest (marked.set idx.toNat true) hmsz' hbounds' hnodup' hfresh']
    rw [sumMarked_eq_sumMarkedLoop validators (marked.set idx.toNat true) hmsz'.symm]
    rw [sumMarked_eq_sumMarkedLoop validators marked hmsz.symm]
    have hfalse : marked[idx.toNat] = false := hfresh idx List.mem_cons_self hidx_mk
    rw [sumMarkedLoop_set_true validators marked idx.toNat hidx_lt hidx_mk hfalse validators.size 0]
    simp only [hidx_lt, ↓reduceIte, ↓reduceDIte]
    omega

private theorem nodup_map_of_inj {α β : Type} (f : α → β) :
    ∀ l : List α, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj f xs hnd.2 fun a ha b hb h =>
      hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) h⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hyx⟩
    have heq := hinj y (List.mem_cons_of_mem _ hy) x List.mem_cons_self hyx
    subst heq
    exact hnd.1 hy

/-- Caller must:
- `state` is an 8-byte aligned, non-wrapping `BeaconState` buffer covering its fixed
  prefix (`Fits state (beaconStateMinBytes a.preset)`).
- `state.validators` `PartRef` points to an 8-byte aligned, non-wrapping `Validator`
  array after the fixed prefix (`validatorsPartOffset m a % 8 = 0`,
  `beaconStateMinBytes a.preset ≤ validatorsPartOffset m a`, and
  `Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a)`).
- `indices` is an 8-byte aligned, non-wrapping `IndexList` buffer covering its header
  and `indicesCount m a` entries (`Fits a.indices (indexListFixedOffset + 8 * indicesCount m a)`).
- Every index in `indices` is strictly below `validatorsCount m a` and all indices are distinct.
- The sum of the referenced validators' `effective_balance` fits in `u64` (`sumBalances m a < 2 ^ 64`).
- `out` is an 8-byte aligned, non-wrapping 8-byte `u64` output buffer (`Fits out 8`).
- `out` is byte-disjoint from `state`'s fixed prefix, `state.validators` array, and `indices`. -/
def entry (m : Memory) (a : Args) : Prop :=
  a.state % 8 = 0 ∧ Fits a.state (beaconStateMinBytes a.preset) ∧
  validatorsPartOffset m a % 8 = 0 ∧ beaconStateMinBytes a.preset ≤ validatorsPartOffset m a ∧
  Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) ∧
  a.indices % 8 = 0 ∧ Fits a.indices (indexListFixedOffset + 8 * indicesCount m a) ∧
  (∀ k, k < indicesCount m a → indexAt m a k < validatorsCount m a) ∧
  (∀ k₁ k₂, k₁ < indicesCount m a → k₂ < indicesCount m a → k₁ ≠ k₂ → indexAt m a k₁ ≠ indexAt m a k₂) ∧
  sumBalances m a < 2 ^ 64 ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧
  Apart a.out 8 a.state (beaconStateMinBytes a.preset) ∧
  Apart a.out 8 (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) ∧
  Apart a.out 8 a.indices (indexListFixedOffset + 8 * indicesCount m a)

theorem getTotalBalance_stateAt_eq (m : Memory) (a : Args) (hent : entry m a) :
    EthLib.Consensus.getTotalBalance (stateAt a.preset m a.state) (indicesAt m a) =
      .ok (UInt64.ofNat (expectedTotalBalance m a)) := by
  rcases hent with ⟨_, _, _, _, _, _, _, hbounds, hnodup, hnoOv, _⟩
  have hsz : (stateAt a.preset m a.state).validators.data.size = validatorsCount m a := by
    rw [stateAt_validators, Array.size_ofFn]
    rfl
  have hfind : (indicesAt m a).find?
      ((stateAt a.preset m a.state).validators.data.size ≤ ·.toNat) = none := by
    rw [List.find?_eq_none]
    intro x hx
    simp only [indicesAt, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨k, hk, rfl⟩
    have hlt : indexAt m a k < 2 ^ 64 := u64At_lt m _
    rw [UInt64.toNat_ofNat_of_lt' hlt, hsz]
    simp [Nat.not_le_of_lt (hbounds k hk)]
  have hidx_bounds : ∀ idx ∈ indicesAt m a,
      idx.toNat < (stateAt a.preset m a.state).validators.data.size := by
    intro idx hx
    simp only [indicesAt, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨k, hk, rfl⟩
    have hlt : indexAt m a k < 2 ^ 64 := u64At_lt m _
    rw [UInt64.toNat_ofNat_of_lt' hlt, hsz]
    exact hbounds k hk
  have hidx_nodup : ((indicesAt m a).map (·.toNat)).Nodup := by
    rw [indicesAt, List.map_map]
    have heq : ((fun x : EthLib.Consensus.ValidatorIndex => x.toNat) ∘
        fun k => UInt64.ofNat (indexAt m a k)) = fun k => indexAt m a k := by
      funext k
      exact UInt64.toNat_ofNat_of_lt' (u64At_lt m _)
    rw [heq]
    refine nodup_map_of_inj (fun k => indexAt m a k) (List.range (indicesCount m a))
      List.nodup_range ?_
    intro k₁ hk₁ k₂ hk₂ hsame
    rw [List.mem_range] at hk₁ hk₂
    exact Classical.byContradiction fun hne => hnodup k₁ k₂ hk₁ hk₂ hne hsame
  have hrep_sz : (Array.replicate (stateAt a.preset m a.state).validators.data.size false).size =
      (stateAt a.preset m a.state).validators.data.size := by
    simp
  have hsumMarked :
      EthLib.Consensus.sumMarked (stateAt a.preset m a.state).validators.data
        (EthLib.Consensus.markIndices (stateAt a.preset m a.state).validators.data.size (indicesAt m a)) =
      sumBalances m a := by
    unfold EthLib.Consensus.markIndices
    rw [foldl_mark_sum _ _ _ hrep_sz hidx_bounds hidx_nodup (by
      intro idx _ h
      simp)]
    rw [sumMarked_eq_sumMarkedLoop _ _ hrep_sz.symm, sumMarkedLoop_replicate_false, Nat.zero_add]
    rw [sumBalances_eq_list_sum]
    simp only [indicesAt, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro k hk
    rw [List.mem_range] at hk
    have hidx_lt : indexAt m a k < 2 ^ 64 := u64At_lt m _
    have hidx_val : (UInt64.ofNat (indexAt m a k)).toNat <
        (stateAt a.preset m a.state).validators.data.size := by
      rw [UInt64.toNat_ofNat_of_lt' hidx_lt, hsz]
      exact hbounds k hk
    simp only [Function.comp_apply, hidx_val, ↓reduceDIte]
    rw [stateAt_validators_eff a.preset m a.state _ hidx_val]
    have htoNat : (UInt64.ofNat (indexAt m a k)).toNat = indexAt m a k :=
      UInt64.toNat_ofNat_of_lt' hidx_lt
    rw [htoNat]
    rfl
  unfold EthLib.Consensus.getTotalBalance
  dsimp only
  rw [hfind, hsumMarked]
  have hnot : ¬ (2 ^ 64 ≤ sumBalances m a) := Nat.not_le_of_lt hnoOv
  rw [ite_eq_right hnot]
  dsimp only [Pure.pure, Except.pure]
  apply congrArg Except.ok
  apply UInt64.toNat_inj.mp
  have hto : (sumBalances m a).toUInt64.toNat = sumBalances m a :=
    UInt64.toNat_ofNat_of_lt' hnoOv
  have hmax : (max (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT (sumBalances m a).toUInt64).toNat =
      max (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT.toNat (sumBalances m a).toUInt64.toNat := by
    by_cases hle : (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT ≤ (sumBalances m a).toUInt64
    · have hle' : (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT.toNat ≤ (sumBalances m a).toUInt64.toNat :=
        UInt64.le_iff_toNat_le.mp hle
      have h1 : max (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT (sumBalances m a).toUInt64 =
          (sumBalances m a).toUInt64 := by
        change (if (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT ≤ (sumBalances m a).toUInt64
            then (sumBalances m a).toUInt64
            else (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT) = _
        rw [ite_eq_left hle]
      have h2 : max (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT.toNat (sumBalances m a).toUInt64.toNat =
          (sumBalances m a).toUInt64.toNat := Nat.max_eq_right hle'
      rw [h1, h2]
    · have hlt' : (sumBalances m a).toUInt64.toNat < (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT.toNat := by
        have : ¬ (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT.toNat ≤ (sumBalances m a).toUInt64.toNat :=
          fun h => hle (UInt64.le_iff_toNat_le.mpr h)
        omega
      have h1 : max (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT (sumBalances m a).toUInt64 =
          (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT := by
        change (if (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT ≤ (sumBalances m a).toUInt64
            then (sumBalances m a).toUInt64
            else (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT) = _
        rw [ite_eq_right hle]
      have h2 : max (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT.toNat (sumBalances m a).toUInt64.toNat =
          (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT.toNat := Nat.max_eq_left (Nat.le_of_lt hlt')
      rw [h1, h2]
  rw [hmax, effectiveBalanceIncrement_eq, hto]
  have hexp_lt : expectedTotalBalance m a < 2 ^ 64 := by
    unfold expectedTotalBalance effectiveBalanceIncrement
    omega
  rw [UInt64.toNat_ofNat_of_lt' hexp_lt]
  rfl

theorem expectedTotalBalance_lt (m : Memory) (a : Args) (hnoOv : sumBalances m a < 2 ^ 64) :
    expectedTotalBalance m a < 2 ^ 64 := by
  unfold expectedTotalBalance effectiveBalanceIncrement
  omega

/-- Declared readable footprint: the `state` fixed prefix, `state.validators` array,
and `indices` `IndexList`. -/
def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state (beaconStateMinBytes a.preset) p ∨
  Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) p ∨
  Within a.indices (indexListFixedOffset + 8 * indicesCount m a) p

/-- Declared writable footprint: the 8-byte `out` buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

/-- Reference behaviour: always returns `LANTERN_OK` (`0`) and writes the total
balance matching `EthLib.Consensus.getTotalBalance` as an 8-byte little-endian `u64`
to `out`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧
  ∃ outVal,
    EthLib.Consensus.getTotalBalance (stateAt a.preset m a.state) (indicesAt m a) = .ok outVal ∧
    HoldsU64 m' a.out outVal.toNat

/-- Function contract for `lantern_get_total_balance` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_get_total_balance"
  entry := entry
  readable := readable
  writable := writable
  state _ _ _ := False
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

end Lantern.Reference.GetTotalBalance
