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
