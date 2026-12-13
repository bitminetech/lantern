import EthLib.Consensus.Gossip.Bid
import LanternReference.Common
import LanternReference.GetPendingBalanceToWithdrawForBuilder

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_get_builder_bid_limit` (`docs/reference/networking.md`,
`EthLib.Consensus.getBuilderBidLimit`).

Role: L1. Calls the Gloas pending balance helper for both presets.
The core ABI reads the builder index through an eight-byte pointer, writes an eight-byte limit
on success, and returns only the status. The reference retains the decoded index as a ghost word
bound to its argument bytes by the complete entry contract.
-/
namespace Lantern.Reference.GetBuilderBidLimit

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- The state extent and the decoded index are proof metadata. -/
structure Args where
  preset : Preset
  state : Nat
  builderIndex : Nat
  builderIndexPtr : Nat
  out : Nat
  stateBytes : Nat
  deriving DecidableEq, Repr

/-- Pointer arguments in core ABI order. -/
def argsList (a : Args) : List Nat := [a.state, a.builderIndexPtr, a.out]

/-- Convert `Args` to callee `GetPendingBalanceToWithdrawForBuilder.Args` using stack pointers. -/
def toPendingArgs (a : Args) (builderIndexPtr outPtr : Nat) :
    GetPendingBalanceToWithdrawForBuilder.Args :=
  ⟨a.preset, a.state, builderIndexPtr, outPtr⟩

/-- Map `Lantern.Models.Preset` to `EthLib.Consensus.Preset`. -/
abbrev toEthLibPreset : Preset → EthLib.Consensus.Preset :=
  GetPendingBalanceToWithdrawForBuilder.toEthLibPreset

/-- Byte offset of `BeaconState.builders` `PartRef` (`gloas`, `include/types.inc`). -/
def buildersOffset : Preset → Nat
  | .mainnet => 0x29c4f8
  | .minimal => 0x2978

/-- Byte offset of `BeaconState.builders.count` (`gloas`). -/
def buildersCountOffset (p : Preset) : Nat :=
  buildersOffset p + 8

/-- Byte offset of `BeaconState.builder_pending_payments` (`gloas`). -/
abbrev builderPendingPaymentsOffset : Preset → Nat :=
  GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset

/-- Byte offset of `BeaconState.builder_pending_withdrawals` `PartRef` (`gloas`). -/
abbrev builderPendingWithdrawalsOffset : Preset → Nat :=
  GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset

/-- Byte offset of `BeaconState.builder_pending_withdrawals.count` (`gloas`). -/
abbrev builderPendingWithdrawalsCountOffset : Preset → Nat :=
  GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset

/-- Minimum fixed-part byte span of `BeaconState` covering `builders`, `builder_pending_payments`,
and `builder_pending_withdrawals`. -/
abbrev beaconStateMinBytes : Preset → Nat :=
  GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes

theorem buildersCountOffset_add8_le (p : Preset) :
    buildersCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

/-- Size in bytes of one `Builder` record (`Builder__mem` in `include/types.inc`). -/
def builderMemBytes : Nat := 0x60

/-- Byte offset of `Builder.balance` within `Builder`. -/
def builderBalanceOffset : Nat := 0x48

/-- `ETH_TO_GWEI = 10^9` (`include/lantern.inc`). -/
def ethToGwei : Nat := 1000000000

abbrev withdrawalMemBytes : Nat := GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes
abbrev withdrawalAmountOffset : Nat := GetPendingBalanceToWithdrawForBuilder.withdrawalAmountOffset
abbrev withdrawalBuilderIndexOffset : Nat := GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndexOffset
abbrev paymentMemBytes : Nat := GetPendingBalanceToWithdrawForBuilder.paymentMemBytes
abbrev paymentAmountOffset : Nat := GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset
abbrev paymentBuilderIndexOffset : Nat := GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset
abbrev paymentsCount : Preset → Nat := GetPendingBalanceToWithdrawForBuilder.paymentsCount

/-- Byte offset of the `builder_pending_withdrawals` part within `BeaconState`. -/
def withdrawalsPartOffset (m : Memory) (a : Args) : Nat :=
  u64At m (a.state + builderPendingWithdrawalsOffset a.preset)

/-- Number of entries in `state.builder_pending_withdrawals` (`PartRef.count`). -/
def withdrawalsCount (m : Memory) (a : Args) : Nat :=
  u64At m (a.state + builderPendingWithdrawalsCountOffset a.preset)

/-- Byte offset of the `builders` part within `BeaconState`. -/
def buildersPartOffset (m : Memory) (a : Args) : Nat :=
  u64At m (a.state + buildersOffset a.preset)

/-- Number of builders in `state.builders` (`PartRef.count`). -/
def buildersCount (m : Memory) (a : Args) : Nat :=
  u64At m (a.state + buildersCountOffset a.preset)

/-- Address of `state.builders[i]` in memory. -/
def builderAddr (m : Memory) (a : Args) (i : Nat) : Nat :=
  a.state + buildersPartOffset m a + builderMemBytes * i

/-- Read `state.builders[a.builderIndex].balance` from memory. -/
def builderBalance (m : Memory) (a : Args) : Nat :=
  u64At m (builderAddr m a a.builderIndex + builderBalanceOffset)

/-- Address of `state.builder_pending_withdrawals[i]` in memory. -/
def withdrawalAddr (m : Memory) (a : Args) (i : Nat) : Nat :=
  a.state + withdrawalsPartOffset m a + withdrawalMemBytes * i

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

theorem u64At_lt (m : Memory) (a : Nat) : u64At m a < 2 ^ 64 :=
  GetPendingBalanceToWithdrawForBuilder.u64At_lt m a

theorem builderBalance_lt (m : Memory) (a : Args) : builderBalance m a < 2 ^ 64 :=
  u64At_lt m _

theorem buildersCount_lt (m : Memory) (a : Args) : buildersCount m a < 2 ^ 64 :=
  u64At_lt m _

private def dummyBuilder : EthLib.Consensus.Builder where
  pubkey := ⟨Vector.replicate 48 0⟩
  version := 0
  executionAddress := Vector.replicate 20 0
  balance := 0
  depositEpoch := 0
  withdrawableEpoch := 0

private def builderAt (p : Preset) (m : Memory) (a : Nat) (i : Nat) :
    EthLib.Consensus.Builder :=
  { dummyBuilder with
    balance := UInt64.ofNat
      (u64At m (a + u64At m (a + buildersOffset p) + builderMemBytes * i + builderBalanceOffset)) }

private def pendingWithdrawalAt (p : Preset) (m : Memory) (a : Nat) (i : Nat) :
    EthLib.Consensus.BuilderPendingWithdrawal where
  feeRecipient := Vector.replicate 20 0
  amount := UInt64.ofNat
    (u64At m (a + u64At m (a + builderPendingWithdrawalsOffset p) +
      withdrawalMemBytes * i + withdrawalAmountOffset))
  builderIndex := UInt64.ofNat
    (u64At m (a + u64At m (a + builderPendingWithdrawalsOffset p) +
      withdrawalMemBytes * i + withdrawalBuilderIndexOffset))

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
memory at `a`, populating `builders`, `builderPendingPayments`, and `builderPendingWithdrawals`. -/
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
  builders := fun _ =>
    ⟨Array.ofFn fun i : Fin (u64At m (a + buildersCountOffset p)) => builderAt p m a i.val⟩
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

private theorem stateAt_builders (p : Preset) (m : Memory) (a : Nat) :
    ((stateAt p m a).builders (by decide)).data =
      Array.ofFn fun i : Fin (u64At m (a + buildersCountOffset p)) => builderAt p m a i.val := rfl

private theorem stateAt_withdrawals (p : Preset) (m : Memory) (a : Nat) :
    ((stateAt p m a).builderPendingWithdrawals (by decide)).data =
      Array.ofFn fun i : Fin (u64At m (a + builderPendingWithdrawalsCountOffset p)) =>
        pendingWithdrawalAt p m a i.val := rfl

/-- EthLib reference: `EthLib.Consensus.getBuilderBidLimit`. -/
def ethLibBidLimit (m : Memory) (a : Args) :
    Except EthLib.Consensus.AccessorError Nat :=
  (EthLib.Consensus.getBuilderBidLimit
    (stateAt a.preset m a.state) (by decide)
    (UInt64.ofNat a.builderIndex)).map UInt64.toNat

/-- Natural-number sum of matching withdrawal amounts in `builder_pending_withdrawals[idx..idx+rem)`. -/
def pendingWithdrawalsSum (m : Memory) (a : Args) : Nat → Nat → Nat
  | _, 0 => 0
  | idx, rem + 1 =>
    (if withdrawalBuilderIndex m a idx = a.builderIndex then withdrawalAmount m a idx else 0) +
      pendingWithdrawalsSum m a (idx + 1) rem

/-- Natural-number sum of matching payment amounts in `builder_pending_payments[idx..idx+rem)`. -/
def pendingPaymentsSum (m : Memory) (a : Args) : Nat → Nat → Nat
  | _, 0 => 0
  | idx, rem + 1 =>
    (if paymentBuilderIndex m a idx = a.builderIndex then paymentAmount m a idx else 0) +
      pendingPaymentsSum m a (idx + 1) rem

/-- Pending withdrawal total (`some total` when `< 2^64`, `none` on overflow). -/
def pendingOutcome (m : Memory) (a : Args) : Option Nat :=
  let total := pendingWithdrawalsSum m a 0 (withdrawalsCount m a) +
    pendingPaymentsSum m a 0 (paymentsCount a.preset)
  if total < 2 ^ 64 then some total else none

/-- Expected `(status / limit)` result for `lantern_get_builder_bid_limit`. -/
def expectedResult (m : Memory) (a : Args) : Except Nat Nat :=
  match pendingOutcome m a with
  | some pending => .ok ((builderBalance m a - pending) / ethToGwei)
  | none => .error Status.INVALID_OVERFLOW

/-- Expected status code returned in `rax` / `x0` / `a0`. -/
def expectedStatus (m : Memory) (a : Args) : Nat :=
  match expectedResult m a with
  | .ok _ => Status.OK
  | .error code => code

private theorem uint64_ofNat_eq_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (UInt64.ofNat x = UInt64.ofNat y) ↔ x = y := by
  constructor
  · intro h
    have := congrArg UInt64.toNat h
    rwa [UInt64.toNat_ofNat_of_lt' hx, UInt64.toNat_ofNat_of_lt' hy] at this
  · intro h; rw [h]

private def withdrawalTerm (m : Memory) (a : Args) (i : Nat) : Nat :=
  if (pendingWithdrawalAt a.preset m a.state i).builderIndex = UInt64.ofNat a.builderIndex
  then (pendingWithdrawalAt a.preset m a.state i).amount.toNat
  else 0

private theorem withdrawalTerm_eq (m : Memory) (a : Args) (ha_lt : a.builderIndex < 2 ^ 64) (i : Nat) :
    withdrawalTerm m a i =
      if withdrawalBuilderIndex m a i = a.builderIndex then withdrawalAmount m a i else 0 := by
  have hamt : (pendingWithdrawalAt a.preset m a.state i).amount.toNat = withdrawalAmount m a i :=
    UInt64.toNat_ofNat_of_lt' (u64At_lt m _)
  have heq : (UInt64.ofNat (withdrawalBuilderIndex m a i) = UInt64.ofNat a.builderIndex) ↔
      withdrawalBuilderIndex m a i = a.builderIndex :=
    uint64_ofNat_eq_iff (u64At_lt m _) ha_lt
  dsimp only [withdrawalTerm]
  have hv : (pendingWithdrawalAt a.preset m a.state i).builderIndex =
      UInt64.ofNat (withdrawalBuilderIndex m a i) := rfl
  rw [hv, hamt]
  by_cases hm : withdrawalBuilderIndex m a i = a.builderIndex
  · simp [hm]
  · have hmu : UInt64.ofNat (withdrawalBuilderIndex m a i) ≠ UInt64.ofNat a.builderIndex :=
      fun h => hm (heq.mp h)
    simp [hm, hmu]

private theorem list_ofFn_withdrawals_eq_sum (m : Memory) (a : Args) (ha_lt : a.builderIndex < 2 ^ 64) :
    ∀ n idx,
      (List.ofFn (fun i : Fin n => withdrawalTerm m a (idx + i.val))).sum =
        pendingWithdrawalsSum m a idx n
  | 0, _ => by simp [pendingWithdrawalsSum]
  | n + 1, idx => by
    rw [List.ofFn_succ, List.sum_cons, Fin.val_zero, Nat.add_zero, withdrawalTerm_eq m a ha_lt]
    have ih := list_ofFn_withdrawals_eq_sum m a ha_lt n (idx + 1)
    have hshift : (fun i : Fin n => withdrawalTerm m a (idx + i.succ.val)) =
        (fun i : Fin n => withdrawalTerm m a (idx + 1 + i.val)) := by
      funext i
      rw [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 i.val, ← Nat.add_assoc]
    rw [hshift, ih]
    rfl

private def paymentTerm (m : Memory) (a : Args) (i : Nat) : Nat :=
  if (pendingPaymentAt a.preset m a.state i).withdrawal.builderIndex = UInt64.ofNat a.builderIndex
  then (pendingPaymentAt a.preset m a.state i).withdrawal.amount.toNat
  else 0

private theorem paymentTerm_eq (m : Memory) (a : Args) (ha_lt : a.builderIndex < 2 ^ 64) (i : Nat) :
    paymentTerm m a i =
      if paymentBuilderIndex m a i = a.builderIndex then paymentAmount m a i else 0 := by
  have hamt : (pendingPaymentAt a.preset m a.state i).withdrawal.amount.toNat =
      paymentAmount m a i :=
    UInt64.toNat_ofNat_of_lt' (u64At_lt m _)
  have heq : (UInt64.ofNat (paymentBuilderIndex m a i) = UInt64.ofNat a.builderIndex) ↔
      paymentBuilderIndex m a i = a.builderIndex :=
    uint64_ofNat_eq_iff (u64At_lt m _) ha_lt
  dsimp only [paymentTerm]
  have hv : (pendingPaymentAt a.preset m a.state i).withdrawal.builderIndex =
      UInt64.ofNat (paymentBuilderIndex m a i) := rfl
  rw [hv, hamt]
  by_cases hm : paymentBuilderIndex m a i = a.builderIndex
  · simp [hm]
  · have hmu : UInt64.ofNat (paymentBuilderIndex m a i) ≠ UInt64.ofNat a.builderIndex :=
      fun h => hm (heq.mp h)
    simp [hm, hmu]

private theorem list_ofFn_payments_eq_sum (m : Memory) (a : Args) (ha_lt : a.builderIndex < 2 ^ 64) :
    ∀ n idx,
      (List.ofFn (fun i : Fin n => paymentTerm m a (idx + i.val))).sum =
        pendingPaymentsSum m a idx n
  | 0, _ => by simp [pendingPaymentsSum]
  | n + 1, idx => by
    rw [List.ofFn_succ, List.sum_cons, Fin.val_zero, Nat.add_zero, paymentTerm_eq m a ha_lt]
    have ih := list_ofFn_payments_eq_sum m a ha_lt n (idx + 1)
    have hshift : (fun i : Fin n => paymentTerm m a (idx + i.succ.val)) =
        (fun i : Fin n => paymentTerm m a (idx + 1 + i.val)) := by
      funext i
      rw [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 i.val, ← Nat.add_assoc]
    rw [hshift, ih]
    rfl

private theorem pendingBuilderTotal_eq_sums (m : Memory) (a : Args) (ha_lt : a.builderIndex < 2 ^ 64) :
    EthLib.Consensus.pendingBuilderTotal (stateAt a.preset m a.state) (by decide) (UInt64.ofNat a.builderIndex) =
      pendingWithdrawalsSum m a 0 (withdrawalsCount m a) +
        pendingPaymentsSum m a 0 (paymentsCount a.preset) := by
  unfold EthLib.Consensus.pendingBuilderTotal EthLib.Consensus.owedBy
  have hwList :
      ((stateAt a.preset m a.state).builderPendingWithdrawals (by decide)).data.toList =
        List.ofFn (fun i : Fin (withdrawalsCount m a) => pendingWithdrawalAt a.preset m a.state i.val) := by
    rw [stateAt_withdrawals]
    exact Array.toList_ofFn
  have hpList :
      (((stateAt a.preset m a.state).builderPendingPayments (by decide)).elements.toList.map (·.withdrawal)) =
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
          if withdrawal.builderIndex = UInt64.ofNat a.builderIndex
          then withdrawal.amount.toNat else 0) ∘
        fun i : Fin (withdrawalsCount m a) => pendingWithdrawalAt a.preset m a.state i.val) =
      (fun i : Fin (withdrawalsCount m a) => withdrawalTerm m a (0 + i.val)) := by
    funext i; dsimp only [Function.comp_def, withdrawalTerm]; rw [Nat.zero_add]
  have hpFun :
      ((fun withdrawal : EthLib.Consensus.BuilderPendingWithdrawal =>
          if withdrawal.builderIndex = UInt64.ofNat a.builderIndex
          then withdrawal.amount.toNat else 0) ∘
        fun i : Fin (paymentsCount a.preset) =>
          (pendingPaymentAt a.preset m a.state i.val).withdrawal) =
      (fun i : Fin (paymentsCount a.preset) => paymentTerm m a (0 + i.val)) := by
    funext i; dsimp only [Function.comp_def, paymentTerm]; rw [Nat.zero_add]
  rw [hwFun, hpFun, list_ofFn_withdrawals_eq_sum m a ha_lt, list_ofFn_payments_eq_sum m a ha_lt]

private theorem getBuilder_stateAt_some {m : Memory} {a : Args}
    (hlt : a.builderIndex < buildersCount m a) :
    EthLib.Consensus.getBuilder (stateAt a.preset m a.state) (by decide)
      (UInt64.ofNat a.builderIndex) =
      .ok (builderAt a.preset m a.state a.builderIndex) := by
  have ha_lt : a.builderIndex < 2 ^ 64 := Nat.lt_trans hlt (buildersCount_lt m a)
  have hidxNat : (UInt64.ofNat a.builderIndex).toNat = a.builderIndex :=
    UInt64.toNat_ofNat_of_lt' ha_lt
  have hinside : (UInt64.ofNat a.builderIndex).toNat <
      (Array.ofFn fun i : Fin (u64At m (a.state + buildersCountOffset a.preset)) =>
        builderAt a.preset m a.state i.val).size := by
    rw [Array.size_ofFn, hidxNat]; exact hlt
  have hgetElem : ((stateAt a.preset m a.state).builders (by decide)).data[(UInt64.ofNat a.builderIndex).toNat]? =
      some (builderAt a.preset m a.state a.builderIndex) := by
    rw [stateAt_builders, Array.getElem?_eq_getElem hinside]
    simp only [Array.getElem_ofFn, hidxNat]
  unfold EthLib.Consensus.getBuilder
  rw [hgetElem]

theorem ethLibBidLimit_eq_expectedResult (m : Memory) (a : Args)
    (hlt : a.builderIndex < buildersCount m a) :
    match ethLibBidLimit m a, expectedResult m a with
    | .ok l1, .ok l2 => l1 = l2
    | .error (.balanceOverflow _), .error s => s = Status.INVALID_OVERFLOW
    | _, _ => False := by
  have ha_lt : a.builderIndex < 2 ^ 64 := Nat.lt_trans hlt (buildersCount_lt m a)
  have hgetB := getBuilder_stateAt_some hlt
  unfold ethLibBidLimit EthLib.Consensus.getBuilderBidLimit
    EthLib.Consensus.getPendingBalanceToWithdrawForBuilder
  rw [hgetB]
  dsimp only [Bind.bind, Except.bind]
  rw [pendingBuilderTotal_eq_sums m a ha_lt]
  unfold EthLib.Base.Uint64.ofNat? expectedResult pendingOutcome
  by_cases hsum : pendingWithdrawalsSum m a 0 (withdrawalsCount m a) +
      pendingPaymentsSum m a 0 (paymentsCount a.preset) < 2 ^ 64
  · simp only [hsum, ↓reduceDIte, ↓reduceIte, Except.map, Pure.pure, Except.pure]
    have hbal_lt : builderBalance m a < 2 ^ 64 := builderBalance_lt m a
    have hbal_eq : (builderAt a.preset m a.state a.builderIndex).balance =
        UInt64.ofNat (builderBalance m a) := rfl
    rw [hbal_eq]
    have hsub_toNat : (EthLib.Base.Uint64.saturatingSub (UInt64.ofNat (builderBalance m a))
        (UInt64.ofNat (pendingWithdrawalsSum m a 0 (withdrawalsCount m a) +
          pendingPaymentsSum m a 0 (paymentsCount a.preset)))).toNat =
        builderBalance m a -
          (pendingWithdrawalsSum m a 0 (withdrawalsCount m a) +
            pendingPaymentsSum m a 0 (paymentsCount a.preset)) := by
      unfold EthLib.Base.Uint64.saturatingSub
      have h1 : (UInt64.ofNat (builderBalance m a)).toNat = builderBalance m a :=
        UInt64.toNat_ofNat_of_lt' hbal_lt
      have h2 : (UInt64.ofNat (pendingWithdrawalsSum m a 0 (withdrawalsCount m a) +
          pendingPaymentsSum m a 0 (paymentsCount a.preset))).toNat =
          pendingWithdrawalsSum m a 0 (withdrawalsCount m a) +
            pendingPaymentsSum m a 0 (paymentsCount a.preset) :=
        UInt64.toNat_ofNat_of_lt' hsum
      by_cases hltb : UInt64.ofNat (pendingWithdrawalsSum m a 0 (withdrawalsCount m a) +
          pendingPaymentsSum m a 0 (paymentsCount a.preset)) < UInt64.ofNat (builderBalance m a)
      · have hltb' : pendingWithdrawalsSum m a 0 (withdrawalsCount m a) +
            pendingPaymentsSum m a 0 (paymentsCount a.preset) < builderBalance m a := by
          have := UInt64.lt_iff_toNat_lt.mp hltb
          rwa [h1, h2] at this
        simp only [hltb, ↓reduceIte]
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hltb), h1, h2]
      · have hgeb : builderBalance m a ≤
            pendingWithdrawalsSum m a 0 (withdrawalsCount m a) +
              pendingPaymentsSum m a 0 (paymentsCount a.preset) := by
          have : ¬(UInt64.ofNat (pendingWithdrawalsSum m a 0 (withdrawalsCount m a) +
              pendingPaymentsSum m a 0 (paymentsCount a.preset))).toNat <
              (UInt64.ofNat (builderBalance m a)).toNat := fun hc =>
            hltb (UInt64.lt_iff_toNat_lt.mpr hc)
          rw [h1, h2] at this
          omega
        simp only [hltb, ↓reduceIte]
        change 0 = _
        omega
    have hof : UInt64.ofNatLT (pendingWithdrawalsSum m a 0 (withdrawalsCount m a) +
          pendingPaymentsSum m a 0 (paymentsCount a.preset)) hsum =
        UInt64.ofNat (pendingWithdrawalsSum m a 0 (withdrawalsCount m a) +
          pendingPaymentsSum m a 0 (paymentsCount a.preset)) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_ofNatLT, UInt64.toNat_ofNat_of_lt' hsum]
    rw [UInt64.toNat_div, hof, hsub_toNat]
    rfl
  · simp [hsum, Except.map, throw, throwThe, MonadExceptOf.throw]

/-- Caller must:
- `state` is an 8-byte aligned, non-wrapping `BeaconState` (`gloas`) buffer covering its fixed
  part (`Fits a.state (beaconStateMinBytes a.preset)`).
- `state.builder_pending_withdrawals` `PartRef` points to an 8-byte aligned, non-wrapping
  `BuilderPendingWithdrawal` array after the fixed part.
- `state.builders` `PartRef` points to an 8-byte aligned, non-wrapping `Builder` array
  after the fixed part (`Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a)`).
- `a.builderIndex < buildersCount m a`. -/
def entry (m : Memory) (a : Args) : Prop :=
  a.state % 8 = 0 ∧ Fits a.state (beaconStateMinBytes a.preset) ∧
  withdrawalsPartOffset m a % 8 = 0 ∧ beaconStateMinBytes a.preset ≤ withdrawalsPartOffset m a ∧
  Fits (a.state + withdrawalsPartOffset m a) (withdrawalMemBytes * withdrawalsCount m a) ∧
  buildersPartOffset m a % 8 = 0 ∧ beaconStateMinBytes a.preset ≤ buildersPartOffset m a ∧
  Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) ∧
  a.builderIndex < buildersCount m a

/-- Declared readable footprint: `state` fixed prefix, `state.builder_pending_withdrawals`,
and `state.builders`. -/
def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state (beaconStateMinBytes a.preset) p ∨
  Within (a.state + withdrawalsPartOffset m a) (withdrawalMemBytes * withdrawalsCount m a) p ∨
  Within (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) p

/-- Declared writable footprint: none (`lantern_get_builder_bid_limit` writes only its stack). -/
def writable (_ : Memory) (_ : Args) (_ : Address) : Prop := False

/-- Reference behaviour: leaves all non-stack memory unchanged (via `Spec.Guarantees.unchanged`) and
status matches `expectedStatus m a`. -/
def result (m : Memory) (a : Args) (status : Nat) (_m' : Memory) : Prop :=
  status = expectedStatus m a

/-- Total peak stack bound per ISA (`48` own + `8` callee on x86-64; `48` + `0` on ARM64/RISC-V). -/
def stackBytes : Isa → Nat
  | .x86_64 => 56
  | .arm64 => 48
  | .riscv64 => 48

/-- Function contract for `lantern_get_builder_bid_limit` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_get_builder_bid_limit"
  entry := entry
  readable := readable
  writable := writable
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result := result
  sufficient _ _ := False
  secret _ _ _ := False
  callees := ["lantern_get_pending_balance_to_withdraw_for_builder"]
  effects _ _ _ effs := effs = []
  stackBound isa _ _ := stackBytes isa

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro _ _ _ _ _ hs _
  cases hs

/-! ### Callee-Composition Helpers (`GetPendingBalanceToWithdrawForBuilder`) -/

private theorem u64At_eq_of_agree {m m' : Memory} {base len : Nat}
    (hagree : SameBytes m m' base len) {off : Nat} (hoff : off + 8 ≤ len) :
    u64At m' (base + off) = u64At m (base + off) := by
  have hrec : ∀ w o, o + w ≤ 8 →
      readLE m' (base + off + o) w = readLE m (base + off + o) w := by
    intro w
    induction w with
    | zero => intro _ _; rfl
    | succ w ih =>
      intro o ho
      unfold readLE
      have hb := hagree (off + o) (by omega)
      have haddr : base + off + o = base + (off + o) := by omega
      have hb' : byteAt m' (base + off + o) = byteAt m (base + off + o) := by
        unfold byteAt; rw [haddr, hb]
      rw [hb', show base + off + o + 1 = base + off + (o + 1) by omega,
        ih (o + 1) (by omega)]
  simpa [u64At] using hrec 8 0 (by omega)

theorem entry_to_pending {m m' : Memory} {a : Args} {idxPtr outPtr : Nat}
    (hent : entry m a)
    (hagree_fixed : SameBytes m m' a.state (beaconStateMinBytes a.preset))
    (hidx8 : idxPtr % 8 = 0) (hidxFit : Fits idxPtr 8)
    (hout8 : outPtr % 8 = 0) (houtFit : Fits outPtr 8)
    (hap1 : Apart outPtr 8 a.state (beaconStateMinBytes a.preset))
    (hap2 : Apart outPtr 8 (a.state + withdrawalsPartOffset m a)
      (withdrawalMemBytes * withdrawalsCount m a))
    (hap3 : Apart outPtr 8 idxPtr 8) :
    GetPendingBalanceToWithdrawForBuilder.entry m' (toPendingArgs a idxPtr outPtr) := by
  rcases hent with ⟨hs8, hsFit, hwo8, hwoGe, hwFit, _, _, _, _⟩
  have hwOff_eq : GetPendingBalanceToWithdrawForBuilder.partOffset m' (toPendingArgs a idxPtr outPtr) =
      withdrawalsPartOffset m a := by
    unfold GetPendingBalanceToWithdrawForBuilder.partOffset withdrawalsPartOffset
    dsimp only [toPendingArgs]
    exact u64At_eq_of_agree hagree_fixed (by cases a.preset <;> decide)
  have hwCnt_eq : GetPendingBalanceToWithdrawForBuilder.partCount m' (toPendingArgs a idxPtr outPtr) =
      withdrawalsCount m a := by
    unfold GetPendingBalanceToWithdrawForBuilder.partCount withdrawalsCount
    dsimp only [toPendingArgs]
    exact u64At_eq_of_agree hagree_fixed (by cases a.preset <;> decide)
  refine ⟨hs8, hsFit, ?_, ?_, ?_, hidx8, hidxFit, hout8, houtFit, hap1, ?_, hap3⟩
  · rw [hwOff_eq]; exact hwo8
  · rw [hwOff_eq]; exact hwoGe
  · rw [hwOff_eq, hwCnt_eq]; exact hwFit
  · rw [hwOff_eq, hwCnt_eq]; exact hap2

theorem readable_to_pending {m m' : Memory} {a : Args} {idxPtr outPtr : Nat}
    (hagree_fixed : SameBytes m m' a.state (beaconStateMinBytes a.preset))
    {p : Address}
    (hp : GetPendingBalanceToWithdrawForBuilder.readable m' (toPendingArgs a idxPtr outPtr) p) :
    readable m a p ∨ Within idxPtr 8 p := by
  have hwOff_eq : GetPendingBalanceToWithdrawForBuilder.partOffset m' (toPendingArgs a idxPtr outPtr) =
      withdrawalsPartOffset m a := by
    unfold GetPendingBalanceToWithdrawForBuilder.partOffset withdrawalsPartOffset
    dsimp only [toPendingArgs]
    exact u64At_eq_of_agree hagree_fixed (by cases a.preset <;> decide)
  have hwCnt_eq : GetPendingBalanceToWithdrawForBuilder.partCount m' (toPendingArgs a idxPtr outPtr) =
      withdrawalsCount m a := by
    unfold GetPendingBalanceToWithdrawForBuilder.partCount withdrawalsCount
    dsimp only [toPendingArgs]
    exact u64At_eq_of_agree hagree_fixed (by cases a.preset <;> decide)
  rcases hp with hp | hp | hp
  · exact Or.inl (Or.inl hp)
  · rw [hwOff_eq, hwCnt_eq] at hp
    exact Or.inl (Or.inr (Or.inl hp))
  · exact Or.inr hp

private theorem payment_offset_bounds (p : Preset) (k : Nat)
    (hk : k < GetPendingBalanceToWithdrawForBuilder.paymentsCount p) :
    GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset p +
      GetPendingBalanceToWithdrawForBuilder.paymentMemBytes * k +
      GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset + 8 ≤
        GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes p ∧
    GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset p +
      GetPendingBalanceToWithdrawForBuilder.paymentMemBytes * k +
      GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset + 8 ≤
        GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes p := by
  cases p <;>
    simp only [GetPendingBalanceToWithdrawForBuilder.paymentsCount,
      GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset,
      GetPendingBalanceToWithdrawForBuilder.paymentMemBytes,
      GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset,
      GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset,
      GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes,
      GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset,
      GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset] at hk ⊢ <;>
    omega

private theorem withdrawalsSum_congr {m m' : Memory} {a : Args} {idxPtr outPtr : Nat}
    (hagree_fixed : SameBytes m m' a.state (beaconStateMinBytes a.preset))
    (hagree_w : SameBytes m m' (a.state + withdrawalsPartOffset m a)
      (withdrawalMemBytes * withdrawalsCount m a))
    (hidx_val : GetPendingBalanceToWithdrawForBuilder.builderIndexVal m' (toPendingArgs a idxPtr outPtr) =
      a.builderIndex) :
    ∀ rem idx, idx + rem ≤ withdrawalsCount m a →
      GetPendingBalanceToWithdrawForBuilder.withdrawalsSuffixSum m' (toPendingArgs a idxPtr outPtr) idx rem =
        pendingWithdrawalsSum m a idx rem := by
  have hwOff_eq : GetPendingBalanceToWithdrawForBuilder.partOffset m' (toPendingArgs a idxPtr outPtr) =
      withdrawalsPartOffset m a := by
    unfold GetPendingBalanceToWithdrawForBuilder.partOffset withdrawalsPartOffset
    dsimp only [toPendingArgs]
    exact u64At_eq_of_agree hagree_fixed (by cases a.preset <;> decide)
  intro rem
  induction rem with
  | zero => intro _ _; rfl
  | succ rem ih =>
    intro idx hle
    unfold GetPendingBalanceToWithdrawForBuilder.withdrawalsSuffixSum pendingWithdrawalsSum
    have hbi : GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndex m' (toPendingArgs a idxPtr outPtr) idx =
        withdrawalBuilderIndex m a idx := by
      unfold GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndex
        GetPendingBalanceToWithdrawForBuilder.withdrawalAddr withdrawalBuilderIndex withdrawalAddr
      rw [hwOff_eq]
      dsimp only [toPendingArgs]
      simpa [Nat.add_assoc] using u64At_eq_of_agree hagree_w
        (by unfold withdrawalMemBytes GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes
            unfold GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndexOffset
            omega)
    have hamt : GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m' (toPendingArgs a idxPtr outPtr) idx =
        withdrawalAmount m a idx := by
      unfold GetPendingBalanceToWithdrawForBuilder.withdrawalAmount
        GetPendingBalanceToWithdrawForBuilder.withdrawalAddr withdrawalAmount withdrawalAddr
      rw [hwOff_eq]
      dsimp only [toPendingArgs]
      simpa [Nat.add_assoc] using u64At_eq_of_agree hagree_w
        (by unfold withdrawalMemBytes GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes
            unfold GetPendingBalanceToWithdrawForBuilder.withdrawalAmountOffset
            omega)
    rw [hbi, hamt, hidx_val, ih (idx + 1) (by omega)]

private theorem paymentsSum_congr {m m' : Memory} {a : Args} {idxPtr outPtr : Nat}
    (hagree_fixed : SameBytes m m' a.state (beaconStateMinBytes a.preset))
    (hidx_val : GetPendingBalanceToWithdrawForBuilder.builderIndexVal m' (toPendingArgs a idxPtr outPtr) =
      a.builderIndex) :
    ∀ rem idx, idx + rem ≤ paymentsCount a.preset →
      GetPendingBalanceToWithdrawForBuilder.paymentsSuffixSum m' (toPendingArgs a idxPtr outPtr) idx rem =
        pendingPaymentsSum m a idx rem := by
  intro rem
  induction rem with
  | zero => intro _ _; rfl
  | succ rem ih =>
    intro idx hle
    unfold GetPendingBalanceToWithdrawForBuilder.paymentsSuffixSum pendingPaymentsSum
    have hle' : idx < GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset := by
      unfold paymentsCount at hle; omega
    have hpb := payment_offset_bounds a.preset idx hle'
    have hbi : GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m' (toPendingArgs a idxPtr outPtr) idx =
        paymentBuilderIndex m a idx := by
      unfold GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex
        GetPendingBalanceToWithdrawForBuilder.paymentAddr paymentBuilderIndex paymentAddr
      dsimp only [toPendingArgs]
      simpa [Nat.add_assoc] using u64At_eq_of_agree hagree_fixed hpb.1
    have hamt : GetPendingBalanceToWithdrawForBuilder.paymentAmount m' (toPendingArgs a idxPtr outPtr) idx =
        paymentAmount m a idx := by
      unfold GetPendingBalanceToWithdrawForBuilder.paymentAmount
        GetPendingBalanceToWithdrawForBuilder.paymentAddr paymentAmount paymentAddr
      dsimp only [toPendingArgs]
      simpa [Nat.add_assoc] using u64At_eq_of_agree hagree_fixed hpb.2
    rw [hbi, hamt, hidx_val, ih (idx + 1) (by omega)]

theorem twoPhaseOutcome_congr {m m' : Memory} {a : Args} {idxPtr outPtr : Nat}
    (hagree_fixed : SameBytes m m' a.state (beaconStateMinBytes a.preset))
    (hagree_w : SameBytes m m' (a.state + withdrawalsPartOffset m a)
      (withdrawalMemBytes * withdrawalsCount m a))
    (hidx_val : GetPendingBalanceToWithdrawForBuilder.builderIndexVal m' (toPendingArgs a idxPtr outPtr) =
      a.builderIndex) :
    GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m' (toPendingArgs a idxPtr outPtr) =
      pendingOutcome m a := by
  have hwCnt_eq : GetPendingBalanceToWithdrawForBuilder.partCount m' (toPendingArgs a idxPtr outPtr) =
      withdrawalsCount m a := by
    unfold GetPendingBalanceToWithdrawForBuilder.partCount withdrawalsCount
    dsimp only [toPendingArgs]
    exact u64At_eq_of_agree hagree_fixed (by cases a.preset <;> decide)
  have hsum_w := withdrawalsSum_congr hagree_fixed hagree_w hidx_val
    (withdrawalsCount m a) 0 (Nat.le_of_eq (Nat.zero_add _))
  have hsum_p := paymentsSum_congr hagree_fixed hidx_val
    (paymentsCount a.preset) 0 (Nat.le_of_eq (Nat.zero_add _))
  have htot : GetPendingBalanceToWithdrawForBuilder.withdrawalsSuffixSum m' (toPendingArgs a idxPtr outPtr) 0
        (GetPendingBalanceToWithdrawForBuilder.partCount m' (toPendingArgs a idxPtr outPtr)) +
      GetPendingBalanceToWithdrawForBuilder.paymentsSuffixSum m' (toPendingArgs a idxPtr outPtr) 0
        (GetPendingBalanceToWithdrawForBuilder.paymentsCount (toPendingArgs a idxPtr outPtr).preset) =
      pendingWithdrawalsSum m a 0 (withdrawalsCount m a) +
        pendingPaymentsSum m a 0 (paymentsCount a.preset) := by
    rw [hwCnt_eq, hsum_w]
    exact congrArg (_ + ·) hsum_p
  rw [GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome_eq]
  unfold pendingOutcome
  dsimp only
  rw [htot]

end Lantern.Reference.GetBuilderBidLimit

namespace Lantern.Reference.GetBuilderBidLimit.ABI

open Lantern.Reference Lantern.Contract Lantern.Models
open Lantern.Reference.GetBuilderBidLimit

abbrev Args := GetBuilderBidLimit.Args

abbrev PendingArgs := GetPendingBalanceToWithdrawForBuilder.ABI.Args
abbrev fixedStateBytes := GetPendingBalanceToWithdrawForBuilder.ABI.fixedStateBytes

/-- Full accessible argument regions. The stored state size and relevant ordered parts lie
inside the independently granted allocation. The rest of the allocation remains borrowed. -/
structure Entry (m : Memory) (a : Args) : Prop where
  stateAligned : a.state % 8 = 0
  stateFits : Fits a.state a.stateBytes
  buildersAligned : buildersPartOffset m a % 8 = 0
  buildersAfterFixed : fixedStateBytes a.preset ≤ buildersPartOffset m a
  buildersInside : buildersPartOffset m a + builderMemBytes * buildersCount m a ≤
    withdrawalsPartOffset m a
  withdrawalsAligned : withdrawalsPartOffset m a % 8 = 0
  withdrawalsInside : withdrawalsPartOffset m a + withdrawalMemBytes * withdrawalsCount m a ≤
    u64At m a.state
  logicalInside : u64At m a.state ≤ a.stateBytes
  indexAligned : a.builderIndexPtr % 8 = 0
  indexFits : Fits a.builderIndexPtr 8
  indexValue : a.builderIndex = u64At m a.builderIndexPtr
  indexValid : a.builderIndex < buildersCount m a
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  outStateApart : Apart a.out 8 a.state a.stateBytes
  outIndexApart : Apart a.out 8 a.builderIndexPtr 8

theorem accessedPrefix_le_fixed (preset : Preset) :
    beaconStateMinBytes preset ≤ fixedStateBytes preset := by
  cases preset <;> decide

theorem Entry.footprint {m : Memory} {a : Args} (h : Entry m a) : GetBuilderBidLimit.entry m a := by
  have hs := h.stateFits
  have hb := h.buildersInside
  have hbf := h.buildersAfterFixed
  have hw := h.withdrawalsInside
  have hl := h.logicalInside
  have hp := accessedPrefix_le_fixed a.preset
  unfold Fits at hs
  refine ⟨h.stateAligned, ?_, h.withdrawalsAligned, by omega, ?_,
    h.buildersAligned, by omega, ?_, h.indexValid⟩ <;> unfold Fits <;> omega

def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state a.stateBytes p ∨ Within a.builderIndexPtr 8 p

def writable (_m : Memory) (a : Args) (p : Address) : Prop := Within a.out 8 p

theorem Entry.readable_of_footprint {m : Memory} {a : Args} (h : Entry m a) {p : Address}
    (read : GetBuilderBidLimit.readable m a p) : readable m a p := by
  left
  have hb := h.buildersInside
  have hbf := h.buildersAfterFixed
  have hw := h.withdrawalsInside
  have hl := h.logicalInside
  have hp := accessedPrefix_le_fixed a.preset
  rcases read with hr | hr | hr <;> unfold Within at hr ⊢ <;> omega

theorem Entry.readable_apart {m : Memory} {a : Args} (h : Entry m a) {p : Address}
    (read : readable m a p) : ¬writable m a p := by
  intro write
  have hs := h.outStateApart
  have hi := h.outIndexApart
  unfold Apart at hs hi
  unfold writable Within at write
  rcases read with hr | hr <;> unfold Within at hr <;> omega

def pendingArgs (a : Args) (index out : Nat) : PendingArgs :=
  { toArgs := toPendingArgs a index out, stateBytes := a.stateBytes }

/-- The two builders PartRef words, selected builder balance, and the referenced pending
balance words are public. All other state bytes can vary independently. -/
inductive PublicByte (m : Memory) (a : Args) : Address → Prop
  | pending {p} : GetPendingBalanceToWithdrawForBuilder.ABI.PublicByte m
      (toPendingArgs a a.builderIndexPtr a.out) p → PublicByte m a p
  | builders {p} : Within (a.state + buildersOffset a.preset) 16 p → PublicByte m a p
  | balance {p} : Within (builderAddr m a a.builderIndex + builderBalanceOffset) 8 p →
      PublicByte m a p

theorem Entry.pendingEntry {m : Memory} {a : Args} (h : Entry m a) :
    GetPendingBalanceToWithdrawForBuilder.ABI.Entry m (pendingArgs a a.builderIndexPtr a.out) := by
  have hf := h.buildersAfterFixed
  have hb := h.buildersInside
  have hw := h.withdrawalsInside
  have hs := h.logicalInside
  refine ⟨h.stateAligned, h.stateFits, h.withdrawalsAligned, ?_, ?_,
    h.indexAligned, h.indexFits, h.outAligned, h.outFits, h.outStateApart, h.outIndexApart⟩
  · change fixedStateBytes a.preset ≤ withdrawalsPartOffset m a
    omega
  · change withdrawalsPartOffset m a + withdrawalMemBytes * withdrawalsCount m a ≤ a.stateBytes
    omega

theorem Entry.public_readable {m : Memory} {a : Args} (h : Entry m a) {p : Address}
    (pubByte : PublicByte m a p) : readable m a p := by
  cases pubByte with
  | pending hp =>
    exact GetPendingBalanceToWithdrawForBuilder.ABI.readable_of_access h.pendingEntry
      hp.inFootprint
  | builders hp =>
    apply h.readable_of_footprint
    left
    unfold Within at hp ⊢
    have hbound := buildersCountOffset_add8_le a.preset
    unfold buildersCountOffset at hbound
    omega
  | balance hp =>
    apply h.readable_of_footprint
    right; right
    have hscale := Nat.mul_le_mul_left builderMemBytes (Nat.succ_le_iff.mpr h.indexValid)
    rw [Nat.mul_succ] at hscale
    unfold Within builderAddr builderBalanceOffset at hp
    have hstride : builderMemBytes = 96 := by decide
    unfold Within
    omega

/-- The word values that determine the wrapper and pending leaf traces. -/
structure PublicInputsAgree (m₁ m₂ : Memory) (a : Args) : Prop where
  pending : GetPendingBalanceToWithdrawForBuilder.ABI.PublicInputsAgree m₁ m₂
    (toPendingArgs a a.builderIndexPtr a.out)
  buildersOffset : buildersPartOffset m₁ a = buildersPartOffset m₂ a
  buildersCount : GetBuilderBidLimit.buildersCount m₁ a = GetBuilderBidLimit.buildersCount m₂ a
  balance : builderBalance m₁ a = builderBalance m₂ a

private theorem agreeWord {m₁ m₂ : Memory} {b : Nat}
    (eq : ∀ j < 8, m₁ (addr (b + j)) = m₂ (addr (b + j))) :
    u64At m₁ b = u64At m₂ b := by
  have hs : SameBytes m₂ m₁ b 8 := eq
  simpa using u64At_eq_of_agree hs (off := 0) (by decide)

theorem publicInputsAgree {m₁ m₂ : Memory} {a : Args} (he : Entry m₁ a)
    (agree : ∀ p, PublicByte m₁ a p → m₁ p = m₂ p) : PublicInputsAgree m₁ m₂ a := by
  have coverPart (j : Nat) (hj : j < 16) :
      Within (a.state + buildersOffset a.preset) 16 (addr (a.state + buildersOffset a.preset + j)) := by
    have hf := he.footprint.2.1
    have hb := buildersCountOffset_add8_le a.preset
    unfold buildersCountOffset at hb
    unfold Fits at hf
    unfold Within addr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have ho : buildersPartOffset m₁ a = buildersPartOffset m₂ a := by
    unfold buildersPartOffset
    exact agreeWord (fun j hj => agree _ (.builders (coverPart j (by omega))))
  have hc : GetBuilderBidLimit.buildersCount m₁ a = GetBuilderBidLimit.buildersCount m₂ a := by
    unfold GetBuilderBidLimit.buildersCount buildersCountOffset
    apply agreeWord
    intro j hj
    exact agree _ (.builders (by
      simpa only [Nat.add_assoc] using coverPart (8 + j) (by omega)))
  have hb : builderBalance m₁ a = builderBalance m₂ a := by
    unfold builderBalance
    have hbase : builderAddr m₁ a a.builderIndex = builderAddr m₂ a a.builderIndex := by
      unfold builderAddr
      rw [ho]
    rw [← hbase]
    apply agreeWord
    intro j hj
    apply agree _ ∘ PublicByte.balance
    have hf := he.footprint.2.2.2.2.2.2.2.1
    have hs := Nat.mul_le_mul_left builderMemBytes (Nat.succ_le_iff.mpr he.indexValid)
    rw [Nat.mul_succ] at hs
    unfold Fits at hf
    unfold Within addr builderAddr builderBalanceOffset at *
    have hstride : builderMemBytes = 96 := by decide
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  exact ⟨GetPendingBalanceToWithdrawForBuilder.ABI.publicInputsAgree he.pendingEntry.footprint
    (fun p hp => agree p (.pending hp)), ho, hc, hb⟩

def result (m : Memory) (a : Args) (status : Nat) (after : Memory) : Prop :=
  (match expectedResult m a with
   | .ok limit => status = Status.OK ∧ u64At after a.out = limit
   | .error code => status = code ∧ SameBytes m after a.out 8) ∧
  SameBytes m after a.state a.stateBytes ∧ SameBytes m after a.builderIndexPtr 8

def spec : Spec Args where
  name := GetBuilderBidLimit.spec.name
  entry := Entry
  readable := readable
  writable := writable
  state _ a p := Within a.state a.stateBytes p
  resourceFootprint _ _ _ := False
  result := result
  sufficient _ _ := True
  secret m a p := ¬PublicByte m a p
  callees := GetBuilderBidLimit.spec.callees
  effects _ _ _ effs := effs = []
  stackBound isa _ _ := stackBytes isa


/-- Actual linked executions on equal public inputs retire the same instruction addresses. -/
def ControlTrace (M : Machine Args) (execution : M.Env → M.Final → List Address → Prop) : Prop :=
  ∀ e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂, spec.entry m₁ a → spec.entry m₂ a →
    M.admissible e₁ m₁ a → M.admissible e₂ m₂ a → M.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    execution e₁ f₁ pcs₁ → execution e₂ f₂ pcs₂ → pcs₁ = pcs₂

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status after _ _ h
  have hresult := h.1
  cases he : pendingOutcome m a with
  | none =>
    simp only [expectedResult, he] at hresult
    rw [hresult.1]
    decide
  | some pending =>
    simp only [expectedResult, he] at hresult
    rw [hresult.1]
    decide

set_option maxHeartbeats 2000000 in
/-- The decoded word, footprint and result all apply to the pinned EthLib calculation. -/
theorem reference_agrees (m : Memory) (a : Args) (h : Entry m a) :
    match ethLibBidLimit m a, expectedResult m a with
    | .ok l1, .ok l2 => l1 = l2
    | .error (.balanceOverflow _), .error s => s = Status.INVALID_OVERFLOW
    | _, _ => False :=
  ethLibBidLimit_eq_expectedResult m a h.indexValid

end Lantern.Reference.GetBuilderBidLimit.ABI
