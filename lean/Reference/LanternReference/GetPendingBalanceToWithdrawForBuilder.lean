import EthLib.Consensus.Builders
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_get_pending_balance_to_withdraw_for_builder` (`docs/reference/block-processing.md`,
`EthLib.Consensus.getPendingBalanceToWithdrawForBuilder`).

Role: L1. Leaf function (`gloas` × `mainnet`/`minimal`).
Arguments: `(state, builder_index, out)` where `state` points to a `BeaconState` (`gloas`)
buffer, `builder_index` points to an 8-byte `u64`, and `out` points to an 8-byte `u64`.
Sums `withdrawal.amount` over `state.builder_pending_withdrawals` and
`payment.withdrawal.amount` over the `2 * SLOTS_PER_EPOCH` entries of
`state.builder_pending_payments` whose `builder_index == *builder_index`.
Returns `Status.OK` (`0`) and writes the sum to `out` when `< 2^64`; returns
`Status.INVALID_OVERFLOW` (`4`) leaving `out` unchanged when `≥ 2^64`.
-/
namespace Lantern.Reference.GetPendingBalanceToWithdrawForBuilder

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- ABI and preset arguments of
`lantern_get_pending_balance_to_withdraw_for_builder(state, builder_index, out)`. -/
structure Args where
  preset : Preset
  state : Nat
  builderIndex : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Pointer arguments in core ABI order (`state`, `builder_index`, `out`). -/
def argsList (a : Args) : List Nat := [a.state, a.builderIndex, a.out]

/-- Map `Lantern.Models.Preset` to `EthLib.Consensus.Preset`. -/
def toEthLibPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => EthLib.Consensus.Preset.mainnet
  | .minimal => EthLib.Consensus.Preset.minimal

/-- Byte offset of `BeaconState.builder_pending_payments` (`gloas`, `include/types.inc`). -/
def builderPendingPaymentsOffset : Preset → Nat
  | .mainnet => 0x29c910
  | .minimal => 0x2998

/-- Byte offset of `BeaconState.builder_pending_withdrawals` `PartRef` (`gloas`, `include/types.inc`). -/
def builderPendingWithdrawalsOffset : Preset → Nat
  | .mainnet => 0x29d710
  | .minimal => 0x2d18

/-- Byte offset of `BeaconState.builder_pending_withdrawals.count` (`gloas`, `include/types.inc`). -/
def builderPendingWithdrawalsCountOffset (p : Preset) : Nat :=
  builderPendingWithdrawalsOffset p + 8

/-- Minimum fixed-part byte span of `BeaconState` covering `builder_pending_payments`
and `builder_pending_withdrawals`. -/
def beaconStateMinBytes (p : Preset) : Nat :=
  builderPendingWithdrawalsCountOffset p + 8

/-- Number of entries in `BeaconState.builder_pending_payments` (`2 * SLOTS_PER_EPOCH`). -/
def paymentsCount : Preset → Nat
  | .mainnet => 64
  | .minimal => 16

theorem paymentsCount_eq_ethlib (p : Preset) :
    paymentsCount p = 2 * (toEthLibPreset p).SLOTS_PER_EPOCH.toNat := by
  cases p <;> decide

/-- Size in bytes of one `BuilderPendingWithdrawal` record (`BuilderPendingWithdrawal__mem`). -/
def withdrawalMemBytes : Nat := 0x28

/-- Byte offset of `BuilderPendingWithdrawal.amount` within a record (`0x18 = 24`). -/
def withdrawalAmountOffset : Nat := 0x18

/-- Byte offset of `BuilderPendingWithdrawal.builder_index` within a record (`0x20 = 32`). -/
def withdrawalBuilderIndexOffset : Nat := 0x20

/-- Size in bytes of one `BuilderPendingPayment` record (`BuilderPendingPayment__mem`). -/
def paymentMemBytes : Nat := 0x38

/-- Byte offset of `BuilderPendingPayment.withdrawal.amount` within a payment (`0x08 + 0x18 = 0x20`). -/
def paymentAmountOffset : Nat := 0x20

/-- Byte offset of `BuilderPendingPayment.withdrawal.builder_index` within a payment (`0x08 + 0x20 = 0x28`). -/
def paymentBuilderIndexOffset : Nat := 0x28

/-- Read `*builder_index` from memory. -/
def builderIndexVal (m : Memory) (a : Args) : Nat :=
  u64At m a.builderIndex

/-- Byte offset of the `builder_pending_withdrawals` part within `BeaconState`. -/
def partOffset (m : Memory) (a : Args) : Nat :=
  u64At m (a.state + builderPendingWithdrawalsOffset a.preset)

/-- Number of entries in `state.builder_pending_withdrawals` (`PartRef.count`). -/
def partCount (m : Memory) (a : Args) : Nat :=
  u64At m (a.state + builderPendingWithdrawalsCountOffset a.preset)

/-- Address of `state.builder_pending_withdrawals[i]` in memory. -/
def withdrawalAddr (m : Memory) (a : Args) (i : Nat) : Nat :=
  a.state + partOffset m a + withdrawalMemBytes * i

/-- Read `state.builder_pending_withdrawals[i].builder_index` from memory. -/
def withdrawalBuilderIndex (m : Memory) (a : Args) (i : Nat) : Nat :=
  u64At m (withdrawalAddr m a i + withdrawalBuilderIndexOffset)

/-- Read `state.builder_pending_withdrawals[i].amount` from memory. -/
def withdrawalAmount (m : Memory) (a : Args) (i : Nat) : Nat :=
  u64At m (withdrawalAddr m a i + withdrawalAmountOffset)

/-- Address of `state.builder_pending_payments[i]` in memory. -/
def paymentAddr (a : Args) (i : Nat) : Nat :=
  a.state + builderPendingPaymentsOffset a.preset + paymentMemBytes * i

/-- Read `state.builder_pending_payments[i].withdrawal.builder_index` from memory. -/
def paymentBuilderIndex (m : Memory) (a : Args) (i : Nat) : Nat :=
  u64At m (paymentAddr a i + paymentBuilderIndexOffset)

/-- Read `state.builder_pending_payments[i].withdrawal.amount` from memory. -/
def paymentAmount (m : Memory) (a : Args) (i : Nat) : Nat :=
  u64At m (paymentAddr a i + paymentAmountOffset)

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

/-- Construct an `EthLib.Consensus.BuilderPendingWithdrawal` from `builder_pending_withdrawals[i]`. -/
private def pendingWithdrawalAt (p : Preset) (m : Memory) (a : Nat) (i : Nat) :
    EthLib.Consensus.BuilderPendingWithdrawal where
  feeRecipient := Vector.replicate 20 0
  amount := UInt64.ofNat
    (u64At m (a + u64At m (a + builderPendingWithdrawalsOffset p) +
      withdrawalMemBytes * i + withdrawalAmountOffset))
  builderIndex := UInt64.ofNat
    (u64At m (a + u64At m (a + builderPendingWithdrawalsOffset p) +
      withdrawalMemBytes * i + withdrawalBuilderIndexOffset))

/-- Construct an `EthLib.Consensus.BuilderPendingPayment` from `builder_pending_payments[i]`. -/
private def pendingPaymentAt (p : Preset) (m : Memory) (a : Nat) (i : Nat) :
    EthLib.Consensus.BuilderPendingPayment where
  weight := 0
  withdrawal :=
    { feeRecipient := Vector.replicate 20 0
      amount := UInt64.ofNat
        (u64At m (a + builderPendingPaymentsOffset p + paymentMemBytes * i + paymentAmountOffset))
      builderIndex := UInt64.ofNat
        (u64At m (a + builderPendingPaymentsOffset p + paymentMemBytes * i + paymentBuilderIndexOffset)) }
  proposerIndex := 0

/-- Construct an `EthLib.Consensus.BeaconState (toEthLibPreset p) .glamsterdam` from
memory at `a`, populating `builderPendingWithdrawals` and `builderPendingPayments`. -/
def stateAt (p : Preset) (m : Memory) (a : Nat) :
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
  validators := .ofData #[] (by cases p <;> decide)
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
  builderPendingPayments := fun _ =>
    .ofVector (Vector.ofFn fun i : Fin (2 * (toEthLibPreset p).SLOTS_PER_EPOCH.toNat) =>
      pendingPaymentAt p m a i.val)
  builderPendingWithdrawals := fun _ =>
    ⟨Array.ofFn fun i : Fin (u64At m (a + builderPendingWithdrawalsCountOffset p)) =>
      pendingWithdrawalAt p m a i.val⟩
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

/-- EthLib reference accessor: `EthLib.Consensus.getPendingBalanceToWithdrawForBuilder`. -/
def ethLibPendingBalance (m : Memory) (a : Args) :
    Except EthLib.Consensus.AccessorError Nat :=
  (EthLib.Consensus.getPendingBalanceToWithdrawForBuilder
    (stateAt a.preset m a.state) (by decide)
    (UInt64.ofNat (builderIndexVal m a))).map UInt64.toNat

/-- Natural-number sum of matching withdrawal amounts in `builder_pending_withdrawals[idx..idx+rem)`. -/
def withdrawalsSuffixSum (m : Memory) (a : Args) : Nat → Nat → Nat
  | _, 0 => 0
  | idx, rem + 1 =>
    (if withdrawalBuilderIndex m a idx = builderIndexVal m a then withdrawalAmount m a idx else 0) +
      withdrawalsSuffixSum m a (idx + 1) rem

/-- Natural-number sum of matching payment amounts in `builder_pending_payments[idx..idx+rem)`. -/
def paymentsSuffixSum (m : Memory) (a : Args) : Nat → Nat → Nat
  | _, 0 => 0
  | idx, rem + 1 =>
    (if paymentBuilderIndex m a idx = builderIndexVal m a then paymentAmount m a idx else 0) +
      paymentsSuffixSum m a (idx + 1) rem

/-- Loop 1 outcome (`builder_pending_withdrawals`) with running accumulator `acc < 2^64`. -/
def withdrawalsLoopOutcome (m : Memory) (a : Args) : Nat → Nat → Nat → Option Nat
  | acc, _, 0 => some acc
  | acc, idx, rem + 1 =>
    if withdrawalBuilderIndex m a idx = builderIndexVal m a then
      let next := acc + withdrawalAmount m a idx
      if next < 2 ^ 64 then withdrawalsLoopOutcome m a next (idx + 1) rem else none
    else
      withdrawalsLoopOutcome m a acc (idx + 1) rem

/-- Loop 2 outcome (`builder_pending_payments`) with running accumulator `acc < 2^64`. -/
def paymentsLoopOutcome (m : Memory) (a : Args) : Nat → Nat → Nat → Option Nat
  | acc, _, 0 => some acc
  | acc, idx, rem + 1 =>
    if paymentBuilderIndex m a idx = builderIndexVal m a then
      let next := acc + paymentAmount m a idx
      if next < 2 ^ 64 then paymentsLoopOutcome m a next (idx + 1) rem else none
    else
      paymentsLoopOutcome m a acc (idx + 1) rem

/-- Combined two-loop outcome matching the assembly execution order. -/
def twoPhaseOutcome (m : Memory) (a : Args) : Option Nat :=
  match withdrawalsLoopOutcome m a 0 0 (partCount m a) with
  | some acc => paymentsLoopOutcome m a acc 0 (paymentsCount a.preset)
  | none => none

theorem withdrawalsLoopOutcome_eq_of_lt (m : Memory) (a : Args) :
    ∀ (rem idx acc : Nat), acc < 2 ^ 64 →
      withdrawalsLoopOutcome m a acc idx rem =
        if acc + withdrawalsSuffixSum m a idx rem < 2 ^ 64
        then some (acc + withdrawalsSuffixSum m a idx rem)
        else none
  | 0, idx, acc, hacc => by
    simp [withdrawalsLoopOutcome, withdrawalsSuffixSum, hacc]
  | rem + 1, idx, acc, hacc => by
    simp only [withdrawalsLoopOutcome, withdrawalsSuffixSum]
    by_cases hmatch : withdrawalBuilderIndex m a idx = builderIndexVal m a
    · simp only [hmatch, ↓reduceIte]
      by_cases hstep : acc + withdrawalAmount m a idx < 2 ^ 64
      · have ih := withdrawalsLoopOutcome_eq_of_lt m a rem (idx + 1)
          (acc + withdrawalAmount m a idx) hstep
        simp only [hstep, ↓reduceIte, ih, Nat.add_assoc]
      · have hge : ¬(acc + (withdrawalAmount m a idx +
            withdrawalsSuffixSum m a (idx + 1) rem) < 2 ^ 64) := by omega
        simp only [hstep, ↓reduceIte, hge]
    · have ih := withdrawalsLoopOutcome_eq_of_lt m a rem (idx + 1) acc hacc
      simp only [hmatch, ↓reduceIte, Nat.zero_add, ih]

theorem paymentsLoopOutcome_eq_of_lt (m : Memory) (a : Args) :
    ∀ (rem idx acc : Nat), acc < 2 ^ 64 →
      paymentsLoopOutcome m a acc idx rem =
        if acc + paymentsSuffixSum m a idx rem < 2 ^ 64
        then some (acc + paymentsSuffixSum m a idx rem)
        else none
  | 0, idx, acc, hacc => by
    simp [paymentsLoopOutcome, paymentsSuffixSum, hacc]
  | rem + 1, idx, acc, hacc => by
    simp only [paymentsLoopOutcome, paymentsSuffixSum]
    by_cases hmatch : paymentBuilderIndex m a idx = builderIndexVal m a
    · simp only [hmatch, ↓reduceIte]
      by_cases hstep : acc + paymentAmount m a idx < 2 ^ 64
      · have ih := paymentsLoopOutcome_eq_of_lt m a rem (idx + 1)
          (acc + paymentAmount m a idx) hstep
        simp only [hstep, ↓reduceIte, ih, Nat.add_assoc]
      · have hge : ¬(acc + (paymentAmount m a idx +
            paymentsSuffixSum m a (idx + 1) rem) < 2 ^ 64) := by omega
        simp only [hstep, ↓reduceIte, hge]
    · have ih := paymentsLoopOutcome_eq_of_lt m a rem (idx + 1) acc hacc
      simp only [hmatch, ↓reduceIte, Nat.zero_add, ih]

theorem twoPhaseOutcome_eq (m : Memory) (a : Args) :
    twoPhaseOutcome m a =
      let total := withdrawalsSuffixSum m a 0 (partCount m a) +
        paymentsSuffixSum m a 0 (paymentsCount a.preset)
      if total < 2 ^ 64 then some total else none := by
  unfold twoPhaseOutcome
  have hw := withdrawalsLoopOutcome_eq_of_lt m a (partCount m a) 0 0 (by decide)
  simp only [Nat.zero_add] at hw
  rw [hw]
  by_cases h1 : withdrawalsSuffixSum m a 0 (partCount m a) < 2 ^ 64
  · simp only [h1, ↓reduceIte]
    exact paymentsLoopOutcome_eq_of_lt m a (paymentsCount a.preset) 0
      (withdrawalsSuffixSum m a 0 (partCount m a)) h1
  · have htot : ¬(withdrawalsSuffixSum m a 0 (partCount m a) +
        paymentsSuffixSum m a 0 (paymentsCount a.preset) < 2 ^ 64) := by omega
    simp only [h1, ↓reduceIte, htot]

private theorem uint64_ofNat_eq_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    UInt64.ofNat x = UInt64.ofNat y ↔ x = y := by
  constructor
  · intro h
    have ht : (UInt64.ofNat x).toNat = (UInt64.ofNat y).toNat := congrArg UInt64.toNat h
    rwa [UInt64.toNat_ofNat_of_lt' hx, UInt64.toNat_ofNat_of_lt' hy] at ht
  · intro h; rw [h]

private def withdrawalTerm (m : Memory) (a : Args) (i : Nat) : Nat :=
  if (pendingWithdrawalAt a.preset m a.state i).builderIndex =
      UInt64.ofNat (builderIndexVal m a)
  then (pendingWithdrawalAt a.preset m a.state i).amount.toNat
  else 0

private theorem withdrawalTerm_eq (m : Memory) (a : Args) (i : Nat) :
    withdrawalTerm m a i =
      if withdrawalBuilderIndex m a i = builderIndexVal m a then withdrawalAmount m a i else 0 := by
  have hamt : (pendingWithdrawalAt a.preset m a.state i).amount.toNat =
      withdrawalAmount m a i :=
    UInt64.toNat_ofNat_of_lt' (u64At_lt m _)
  have heq : (UInt64.ofNat (withdrawalBuilderIndex m a i) =
      UInt64.ofNat (builderIndexVal m a)) ↔
      withdrawalBuilderIndex m a i = builderIndexVal m a :=
    uint64_ofNat_eq_iff (u64At_lt m _) (u64At_lt m _)
  dsimp only [withdrawalTerm]
  have hv : (pendingWithdrawalAt a.preset m a.state i).builderIndex =
      UInt64.ofNat (withdrawalBuilderIndex m a i) := rfl
  rw [hv, hamt]
  by_cases hm : withdrawalBuilderIndex m a i = builderIndexVal m a
  · have hmu := heq.mpr hm; simp [hm]
  · have hmu : UInt64.ofNat (withdrawalBuilderIndex m a i) ≠ UInt64.ofNat (builderIndexVal m a) :=
      fun h => hm (heq.mp h)
    simp [hm, hmu]

private theorem list_ofFn_withdrawals_eq_suffixSum (m : Memory) (a : Args) :
    ∀ n idx,
      (List.ofFn (fun i : Fin n => withdrawalTerm m a (idx + i.val))).sum =
        withdrawalsSuffixSum m a idx n
  | 0, idx => by simp [withdrawalsSuffixSum]
  | n + 1, idx => by
    rw [List.ofFn_succ, List.sum_cons, Fin.val_zero, Nat.add_zero, withdrawalTerm_eq]
    have ih := list_ofFn_withdrawals_eq_suffixSum m a n (idx + 1)
    have hshift : (fun i : Fin n => withdrawalTerm m a (idx + i.succ.val)) =
        (fun i : Fin n => withdrawalTerm m a (idx + 1 + i.val)) := by
      funext i
      rw [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 i.val, ← Nat.add_assoc]
    rw [hshift, ih]
    rfl

private def paymentTerm (m : Memory) (a : Args) (i : Nat) : Nat :=
  if (pendingPaymentAt a.preset m a.state i).withdrawal.builderIndex =
      UInt64.ofNat (builderIndexVal m a)
  then (pendingPaymentAt a.preset m a.state i).withdrawal.amount.toNat
  else 0

private theorem paymentTerm_eq (m : Memory) (a : Args) (i : Nat) :
    paymentTerm m a i =
      if paymentBuilderIndex m a i = builderIndexVal m a then paymentAmount m a i else 0 := by
  have hamt : (pendingPaymentAt a.preset m a.state i).withdrawal.amount.toNat =
      paymentAmount m a i :=
    UInt64.toNat_ofNat_of_lt' (u64At_lt m _)
  have heq : (UInt64.ofNat (paymentBuilderIndex m a i) =
      UInt64.ofNat (builderIndexVal m a)) ↔
      paymentBuilderIndex m a i = builderIndexVal m a :=
    uint64_ofNat_eq_iff (u64At_lt m _) (u64At_lt m _)
  dsimp only [paymentTerm]
  have hv : (pendingPaymentAt a.preset m a.state i).withdrawal.builderIndex =
      UInt64.ofNat (paymentBuilderIndex m a i) := rfl
  rw [hv, hamt]
  by_cases hm : paymentBuilderIndex m a i = builderIndexVal m a
  · have hmu := heq.mpr hm; simp [hm]
  · have hmu : UInt64.ofNat (paymentBuilderIndex m a i) ≠ UInt64.ofNat (builderIndexVal m a) :=
      fun h => hm (heq.mp h)
    simp [hm, hmu]

private theorem list_ofFn_payments_eq_suffixSum (m : Memory) (a : Args) :
    ∀ n idx,
      (List.ofFn (fun i : Fin n => paymentTerm m a (idx + i.val))).sum =
        paymentsSuffixSum m a idx n
  | 0, idx => by simp [paymentsSuffixSum]
  | n + 1, idx => by
    rw [List.ofFn_succ, List.sum_cons, Fin.val_zero, Nat.add_zero, paymentTerm_eq]
    have ih := list_ofFn_payments_eq_suffixSum m a n (idx + 1)
    have hshift : (fun i : Fin n => paymentTerm m a (idx + i.succ.val)) =
        (fun i : Fin n => paymentTerm m a (idx + 1 + i.val)) := by
      funext i
      rw [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 i.val, ← Nat.add_assoc]
    rw [hshift, ih]
    rfl

private theorem ethLibTotal_eq (m : Memory) (a : Args) :
    EthLib.Consensus.pendingBuilderTotal
        (stateAt a.preset m a.state) (by decide) (UInt64.ofNat (builderIndexVal m a)) =
      withdrawalsSuffixSum m a 0 (partCount m a) +
        paymentsSuffixSum m a 0 (paymentsCount a.preset) := by
  unfold EthLib.Consensus.pendingBuilderTotal EthLib.Consensus.owedBy
  have hwList :
      ((stateAt a.preset m a.state).builderPendingWithdrawals (by decide)).data.toList =
        List.ofFn (fun i : Fin (partCount m a) => pendingWithdrawalAt a.preset m a.state i.val) := by
    change (Array.ofFn fun i : Fin (partCount m a) =>
      pendingWithdrawalAt a.preset m a.state i.val).toList = _
    rw [Array.toList_ofFn]
  have hpList :
      (((stateAt a.preset m a.state).builderPendingPayments (by decide)).elements.toList.map
        (·.withdrawal)) =
        List.ofFn (fun i : Fin (paymentsCount a.preset) =>
          (pendingPaymentAt a.preset m a.state i.val).withdrawal) := by
    have hvec :
        ((stateAt a.preset m a.state).builderPendingPayments (by decide)).elements.toList =
          List.ofFn (fun i : Fin (2 * (toEthLibPreset a.preset).SLOTS_PER_EPOCH.toNat) =>
            pendingPaymentAt a.preset m a.state i.val) := by
      change (Vector.ofFn fun i : Fin (2 * (toEthLibPreset a.preset).SLOTS_PER_EPOCH.toNat) =>
        pendingPaymentAt a.preset m a.state i.val).toList = _
      rw [Vector.toList_ofFn]
    rw [hvec, List.map_ofFn]
    cases a.preset <;> rfl
  rw [hwList, hpList, List.map_ofFn, List.map_ofFn]
  have hwFun :
      ((fun withdrawal : EthLib.Consensus.BuilderPendingWithdrawal =>
          if withdrawal.builderIndex = UInt64.ofNat (builderIndexVal m a)
          then withdrawal.amount.toNat else 0) ∘
        fun i : Fin (partCount m a) => pendingWithdrawalAt a.preset m a.state i.val) =
      (fun i : Fin (partCount m a) => withdrawalTerm m a (0 + i.val)) := by
    funext i; dsimp only [Function.comp_def, withdrawalTerm]; rw [Nat.zero_add]
  have hpFun :
      ((fun withdrawal : EthLib.Consensus.BuilderPendingWithdrawal =>
          if withdrawal.builderIndex = UInt64.ofNat (builderIndexVal m a)
          then withdrawal.amount.toNat else 0) ∘
        fun i : Fin (paymentsCount a.preset) =>
          (pendingPaymentAt a.preset m a.state i.val).withdrawal) =
      (fun i : Fin (paymentsCount a.preset) => paymentTerm m a (0 + i.val)) := by
    funext i; dsimp only [Function.comp_def, paymentTerm]; rw [Nat.zero_add]
  rw [hwFun, hpFun, list_ofFn_withdrawals_eq_suffixSum, list_ofFn_payments_eq_suffixSum]

theorem ethLibPendingBalance_eq (m : Memory) (a : Args) :
    ethLibPendingBalance m a =
      match twoPhaseOutcome m a with
      | some total => .ok total
      | none => .error (.balanceOverflow
          (withdrawalsSuffixSum m a 0 (partCount m a) +
            paymentsSuffixSum m a 0 (paymentsCount a.preset))) := by
  unfold ethLibPendingBalance EthLib.Consensus.getPendingBalanceToWithdrawForBuilder
  rw [ethLibTotal_eq m a, twoPhaseOutcome_eq m a]
  dsimp only
  unfold EthLib.Base.Uint64.ofNat?
  by_cases hlt : withdrawalsSuffixSum m a 0 (partCount m a) +
      paymentsSuffixSum m a 0 (paymentsCount a.preset) < 2 ^ 64
  · simp only [hlt, ↓reduceDIte, ↓reduceIte, Except.map, pure, Except.pure]
    rw [UInt64.toNat_ofNatLT]
  · simp [hlt, Except.map, throw, throwThe, MonadExceptOf.throw]

/-- Caller must:
- `state` is an 8-byte aligned, non-wrapping `BeaconState` (`gloas`) buffer covering its fixed
  part through `builder_pending_withdrawals` (`Fits a.state (beaconStateMinBytes a.preset)`).
- `state.builder_pending_withdrawals` `PartRef` points to an 8-byte aligned, non-wrapping
  `BuilderPendingWithdrawal` array after the fixed part
  (`beaconStateMinBytes a.preset ≤ partOffset m a` and
  `Fits (a.state + partOffset m a) (withdrawalMemBytes * partCount m a)`).
- `builder_index` is an 8-byte aligned, non-wrapping `u64` buffer.
- `out` is an 8-byte aligned, non-wrapping `u64` output buffer, byte-disjoint from
  `state` fixed prefix, `state.builder_pending_withdrawals`, and `builder_index`. -/
def entry (m : Memory) (a : Args) : Prop :=
  a.state % 8 = 0 ∧ Fits a.state (beaconStateMinBytes a.preset) ∧
  partOffset m a % 8 = 0 ∧ beaconStateMinBytes a.preset ≤ partOffset m a ∧
  Fits (a.state + partOffset m a) (withdrawalMemBytes * partCount m a) ∧
  a.builderIndex % 8 = 0 ∧ Fits a.builderIndex 8 ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧
  Apart a.out 8 a.state (beaconStateMinBytes a.preset) ∧
  Apart a.out 8 (a.state + partOffset m a) (withdrawalMemBytes * partCount m a) ∧
  Apart a.out 8 a.builderIndex 8

/-- Declared readable footprint: `state` fixed prefix (which includes `builder_pending_payments`),
`state.builder_pending_withdrawals` array, and `builder_index`. -/
def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state (beaconStateMinBytes a.preset) p ∨
  Within (a.state + partOffset m a) (withdrawalMemBytes * partCount m a) p ∨
  Within a.builderIndex 8 p

/-- Declared writable footprint: the 8-byte `out` buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

/-- Reference behaviour backed by `EthLib.Consensus.getPendingBalanceToWithdrawForBuilder`:
returns `LANTERN_OK` (`0`) and writes the sum to `out` when `< 2^64`, or returns
`LANTERN_INVALID_OVERFLOW` (`4`) leaving `out` unchanged when `≥ 2^64`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  (∃ total, ethLibPendingBalance m a = .ok total ∧
    status = Status.OK ∧ HoldsU64 m' a.out total) ∨
  (∃ total, ethLibPendingBalance m a = .error (.balanceOverflow total) ∧
    status = Status.INVALID_OVERFLOW ∧ SameBytes m m' a.out 8)

theorem result_eq_twoPhaseOutcome (m : Memory) (a : Args) (status : Nat) (m' : Memory) :
    result m a status m' ↔
      match twoPhaseOutcome m a with
      | some total => status = Status.OK ∧ HoldsU64 m' a.out total
      | none => status = Status.INVALID_OVERFLOW ∧ SameBytes m m' a.out 8 := by
  unfold result
  rw [ethLibPendingBalance_eq m a]
  cases twoPhaseOutcome m a with
  | some total => simp
  | none => simp

/-- Function contract for `lantern_get_pending_balance_to_withdraw_for_builder`
(`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_get_pending_balance_to_withdraw_for_builder"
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
  dsimp only [spec] at h
  rcases h with ⟨_, _, hs, _⟩ | ⟨_, _, hs, _⟩
  · rw [hs]; decide
  · rw [hs]; decide

end Lantern.Reference.GetPendingBalanceToWithdrawForBuilder

namespace Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI

open Lantern.Reference Lantern.Contract Lantern.Models
open Lantern.Reference.GetPendingBalanceToWithdrawForBuilder

/-- The complete, independently granted state-buffer size is proof metadata. -/
structure Args extends GetPendingBalanceToWithdrawForBuilder.Args where
  stateBytes : Nat
  deriving DecidableEq, Repr

/-- The complete fixed Gloas state layout, through the payload timeliness committee window. -/
def fixedStateBytes : Preset → Nat
  | .mainnet => 0x2fd740
  | .minimal => 0x3948

private theorem accessedPrefix_le_fixedState (p : Preset) :
    beaconStateMinBytes p ≤ fixedStateBytes p := by
  cases p <;> decide

/-- The leaf's used PartRef lies inside the independent grant. The other state bytes are
opaque to this accessor, including other parts and unoccupied capacity. -/
structure Entry (m : Memory) (a : Args) : Prop where
  stateAligned : a.state % 8 = 0
  stateFits : Fits a.state a.stateBytes
  partAligned : partOffset m a.toArgs % 8 = 0
  partAfterFixed : fixedStateBytes a.preset ≤ partOffset m a.toArgs
  partInside : partOffset m a.toArgs + withdrawalMemBytes * partCount m a.toArgs ≤ a.stateBytes
  indexAligned : a.builderIndex % 8 = 0
  indexFits : Fits a.builderIndex 8
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  outStateApart : Apart a.out 8 a.state a.stateBytes
  outIndexApart : Apart a.out 8 a.builderIndex 8

theorem Entry.footprint {m : Memory} {a : Args} (h : Entry m a) :
    GetPendingBalanceToWithdrawForBuilder.entry m a.toArgs := by
  have hf := h.stateFits
  have hp := h.partInside
  have hpart := h.partAfterFixed
  have hfixed := accessedPrefix_le_fixedState a.preset
  have hsep := h.outStateApart
  unfold Fits at hf
  unfold Apart at hsep
  refine ⟨h.stateAligned, ?_, h.partAligned, by omega, ?_, h.indexAligned,
    h.indexFits, h.outAligned, h.outFits, ?_, ?_, h.outIndexApart⟩
  · unfold Fits; omega
  · unfold Fits; omega
  · unfold Apart; omega
  · unfold Apart; omega

def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state a.stateBytes p ∨ Within a.builderIndex 8 p

theorem readable_of_access {m : Memory} {a : Args} {p : Address} (h : Entry m a)
    (read : GetPendingBalanceToWithdrawForBuilder.readable m a.toArgs p) : readable m a p := by
  have hp := h.partInside
  have hpart := h.partAfterFixed
  have hfixed := accessedPrefix_le_fixedState a.preset
  rcases read with hprefix | hpartRead | hindex
  · left
    unfold Within at hprefix ⊢
    omega
  · left
    unfold Within at hpartRead ⊢
    omega
  · exact Or.inr hindex

private theorem addrWithin {base bytes i : Nat} (fit : Fits base bytes) (hi : i < bytes) :
    Within base bytes (addr (base + i)) := by
  unfold Fits at fit
  unfold Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Exactly the argument bytes read for matching, accumulation and layout. -/
inductive PublicByte (m : Memory) (a : GetPendingBalanceToWithdrawForBuilder.Args) : Address → Prop
  | index {p} : Within a.builderIndex 8 p → PublicByte m a p
  | partRef {p} :
      Within (a.state + builderPendingWithdrawalsOffset a.preset) 16 p → PublicByte m a p
  | withdrawal {p i} : i < partCount m a →
      Within (withdrawalAddr m a i + withdrawalAmountOffset) 16 p → PublicByte m a p
  | payment {p i} : i < paymentsCount a.preset →
      Within (paymentAddr a i + paymentAmountOffset) 16 p → PublicByte m a p

theorem PublicByte.inFootprint {m : Memory} {a : GetPendingBalanceToWithdrawForBuilder.Args}
    {p : Address} (h : PublicByte m a p) : GetPendingBalanceToWithdrawForBuilder.readable m a p := by
  cases h with
  | index hi => exact Or.inr (Or.inr hi)
  | partRef hr =>
    left
    unfold Within beaconStateMinBytes builderPendingWithdrawalsCountOffset at *
    omega
  | withdrawal hi hw =>
    right; left
    have hscale := Nat.mul_le_mul_left withdrawalMemBytes (Nat.succ_le_iff.mpr hi)
    unfold Within withdrawalAddr withdrawalAmountOffset withdrawalMemBytes at *
    omega
  | payment hi hp =>
    left
    have hscale := Nat.mul_le_mul_left paymentMemBytes (Nat.succ_le_iff.mpr hi)
    have he : builderPendingPaymentsOffset a.preset + paymentMemBytes * paymentsCount a.preset
        ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
    unfold Within paymentAddr paymentAmountOffset paymentMemBytes at *
    omega

/-- The public words that determine both loop decisions and the returned result. -/
structure PublicInputsAgree (m₁ m₂ : Memory) (a : GetPendingBalanceToWithdrawForBuilder.Args) : Prop where
  index : builderIndexVal m₁ a = builderIndexVal m₂ a
  offset : partOffset m₁ a = partOffset m₂ a
  count : partCount m₁ a = partCount m₂ a
  withdrawals : ∀ i < partCount m₁ a,
    withdrawalBuilderIndex m₁ a i = withdrawalBuilderIndex m₂ a i ∧
    withdrawalAmount m₁ a i = withdrawalAmount m₂ a i
  payments : ∀ i < paymentsCount a.preset,
    paymentBuilderIndex m₁ a i = paymentBuilderIndex m₂ a i ∧
    paymentAmount m₁ a i = paymentAmount m₂ a i

private theorem readLE_public {m₁ m₂ : Memory} {a : GetPendingBalanceToWithdrawForBuilder.Args}
    (agree : ∀ p, PublicByte m₁ a p → m₁ p = m₂ p) :
    ∀ n b, Fits b n → (∀ p, Within b n p → PublicByte m₁ a p) →
      readLE m₁ b n = readLE m₂ b n := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro b fit allowed
    have h := agree (addr b) (allowed _ (addrWithin fit (Nat.zero_lt_succ n)))
    rw [readLE, readLE]
    unfold byteAt
    rw [h, ih (b + 1)]
    · unfold Fits at fit ⊢; omega
    · intro p hp
      apply allowed p
      unfold Within at hp ⊢
      omega

theorem publicInputsAgree {m₁ m₂ : Memory} {a : GetPendingBalanceToWithdrawForBuilder.Args}
    (entry : GetPendingBalanceToWithdrawForBuilder.entry m₁ a)
    (agree : ∀ p, PublicByte m₁ a p → m₁ p = m₂ p) : PublicInputsAgree m₁ m₂ a := by
  obtain ⟨_, fixedFit, _, _, withdrawalFit, _, indexFit, _⟩ := entry
  have offset : partOffset m₁ a = partOffset m₂ a := by
    apply readLE_public agree 8
    · simp only [Fits, beaconStateMinBytes, builderPendingWithdrawalsCountOffset] at fixedFit ⊢
      omega
    · intro p hp; apply PublicByte.partRef
      unfold Within at hp ⊢; omega
  refine ⟨readLE_public agree 8 a.builderIndex indexFit (fun _ => PublicByte.index),
    offset, ?_, ?_, ?_⟩
  · apply readLE_public agree 8
    · exact fixedFit
    · intro p hp; apply PublicByte.partRef
      simp only [Within, builderPendingWithdrawalsCountOffset] at hp ⊢; omega
  · intro i hi
    have hshift : withdrawalAddr m₁ a i = withdrawalAddr m₂ a i := by
      unfold withdrawalAddr; rw [offset]
    have hscale := Nat.mul_le_mul_left withdrawalMemBytes (Nat.succ_le_iff.mpr hi)
    have hword (off : Nat) (hl : withdrawalAmountOffset ≤ off) (hu : off + 8 ≤ withdrawalMemBytes) :
        u64At m₁ (withdrawalAddr m₁ a i + off) = u64At m₂ (withdrawalAddr m₁ a i + off) := by
      apply readLE_public agree 8
      · simp only [Fits, withdrawalAddr] at withdrawalFit ⊢
        rw [Nat.mul_succ] at hscale
        omega
      · intro p hp; apply PublicByte.withdrawal hi
        simp only [Within, withdrawalAmountOffset, withdrawalMemBytes] at hp hu hl ⊢
        omega
    simp only [withdrawalBuilderIndex, withdrawalAmount, ← hshift]
    exact ⟨hword _ (by decide) (by decide), hword _ (by decide) (by decide)⟩
  · intro i hi
    have hscale := Nat.mul_le_mul_left paymentMemBytes (Nat.succ_le_iff.mpr hi)
    have he : builderPendingPaymentsOffset a.preset + paymentMemBytes * paymentsCount a.preset
        ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
    have hword (off : Nat) (hl : paymentAmountOffset ≤ off) (hu : off + 8 ≤ paymentAmountOffset + 16) :
        u64At m₁ (paymentAddr a i + off) = u64At m₂ (paymentAddr a i + off) := by
      apply readLE_public agree 8
      · simp only [Fits, paymentAddr, paymentAmountOffset, paymentMemBytes] at fixedFit hscale he hu ⊢
        omega
      · intro p hp; apply PublicByte.payment hi
        unfold Within at hp ⊢
        omega
    exact ⟨hword _ (by decide) (by decide), hword _ (by decide) (by decide)⟩

/-- The leaf preserves both complete read-only input buffers on every return.
On overflow, the original EthLib-backed result also preserves all eight output bytes. -/
def spec : Spec Args where
  name := GetPendingBalanceToWithdrawForBuilder.spec.name
  entry := Entry
  readable := readable
  writable m a := GetPendingBalanceToWithdrawForBuilder.writable m a.toArgs
  state _ a p := Within a.state a.stateBytes p
  resourceFootprint _ _ _ := False
  result m a status after :=
    GetPendingBalanceToWithdrawForBuilder.result m a.toArgs status after ∧
    SameBytes m after a.state a.stateBytes ∧ SameBytes m after a.builderIndex 8
  sufficient _ _ := True
  secret m a p := ¬PublicByte m a.toArgs p
  callees := []
  effects _ _ _ effs := effs = []
  stackBound isa m a := GetPendingBalanceToWithdrawForBuilder.spec.stackBound isa m a.toArgs

theorem agreePublicBytes {m₁ m₂ : Memory} {a : Args} (entry : Entry m₁ a)
    (h : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    ∀ p, PublicByte m₁ a.toArgs p → m₁ p = m₂ p :=
  fun p hp => h p (readable_of_access entry hp.inFootprint) (fun hn => hn hp)

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status after entry _ result
  exact GetPendingBalanceToWithdrawForBuilder.capacity m a.toArgs status after
    entry.footprint trivial result.1

/-- Keep the same loaded machine and execution. Require authority over the full state allocation,
and include each ISA's modeled noninteger ABI guarantees in its returned predicate. -/
def machine (M : Machine GetPendingBalanceToWithdrawForBuilder.Args)
    (readableAt : M.Env → Address → Prop) (preserves : M.Env → M.Final → Prop) :
    Machine Args where
  Env := M.Env
  Final := M.Final
  admissible e m a :=
    M.admissible e m a.toArgs ∧ (∀ p, Within a.state a.stateBytes p → readableAt e p ∧ ¬M.stack e p)
  stack := M.stack
  exec := M.exec
  returned e f := M.returned e f ∧ preserves e f
  samePublic := M.samePublic

/-- Two admissible executions agree on every instruction fetch, including both possible returns. -/
def ControlTrace (M : Machine Args) (execution : M.Env → M.Final → List Address → Prop) : Prop :=
  ∀ e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂, spec.entry m₁ a → spec.entry m₂ a →
    M.admissible e₁ m₁ a → M.admissible e₂ m₂ a → M.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    execution e₁ f₁ pcs₁ → execution e₂ f₂ pcs₂ → pcs₁ = pcs₂

private theorem outsideOutput {out base bytes : Nat} {p : Address}
    (apart : Apart out 8 base bytes) (inside : Within base bytes p) : ¬Within out 8 p := by
  unfold Apart at apart
  unfold Within at inside ⊢
  omega

theorem equal {isa : Isa} {bound : Memory → GetPendingBalanceToWithdrawForBuilder.Args → Nat}
    {M : Machine GetPendingBalanceToWithdrawForBuilder.Args}
    (authority : M.Env → Address → Prop) (preserves : M.Env → M.Final → Prop)
    (h : GetPendingBalanceToWithdrawForBuilder.spec.Equal isa bound M)
    (preservesOnReturn : ∀ e m a f run, GetPendingBalanceToWithdrawForBuilder.entry m a →
      M.admissible e m a → M.exec e f run → preserves e f)
    (indexApart : ∀ e m a p, M.admissible e m a → Within a.builderIndex 8 p → ¬M.stack e p) :
    spec.Equal isa (fun m a => bound m a.toArgs) (machine M authority preserves) := by
  intro e m a entry ⟨hadm, hfull⟩
  obtain ⟨terminates, correct⟩ := h e m a.toArgs entry.footprint hadm
  refine ⟨terminates, fun f run exec => ?_⟩
  obtain ⟨hg, hr⟩ := correct f run exec
  have stateUnchanged (p : Address) (hp : Within a.state a.stateBytes p) : run.after p = m p :=
    hg.unchanged p (outsideOutput entry.outStateApart hp) id (hfull p hp).2
  have indexUnchanged (p : Address) (hp : Within a.builderIndex 8 p) : run.after p = m p :=
    hg.unchanged p (outsideOutput entry.outIndexApart hp) id (indexApart e m a.toArgs p hadm hp)
  refine ⟨⟨⟨hg.result, ?_, ?_⟩, hg.writes, ?_, hg.unchanged, fun _ => stateUnchanged,
    hg.noFailedEffects, hg.calls, hg.stack, hg.steps, hg.effects⟩,
    hr, preservesOnReturn e m a.toArgs f run entry.footprint hadm exec⟩
  · intro i hi
    exact stateUnchanged _ (addrWithin entry.stateFits hi)
  · intro i hi
    exact indexUnchanged _ (addrWithin entry.indexFits hi)
  · intro p hp
    rcases hg.reads p hp with read | write | resource
    · exact Or.inl (readable_of_access entry read)
    · exact Or.inr (Or.inl write)
    · exact False.elim resource


end Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI
