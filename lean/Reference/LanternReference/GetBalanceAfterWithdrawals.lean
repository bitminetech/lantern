import EthLib.Consensus.Transition.Withdrawals
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_get_balance_after_withdrawals` (`docs/reference/block-processing.md`,
`EthLib.Consensus.getBalanceAfterWithdrawals`).

Role: L1. Leaf function (`<fork>.o`, capella..gloas × 2 presets).
Arguments: `(state, validator_index, withdrawals, out)` where `state` points to a
`BeaconState` buffer, `validator_index` points to an 8-byte `u64` validator index
below `state.balances.count`, `withdrawals` points to a `Withdrawals` list value,
and `out` points to an 8-byte `u64` output buffer.
Returns `LANTERN_OK` (`0`) and writes `state.balances[validator_index] - withdrawn`
to `out`, or returns `LANTERN_INVALID_OVERFLOW` (`4`) when the sum of withdrawal
amounts for `validator_index` reaches `2^64` or exceeds `state.balances[validator_index]`.
-/
namespace Lantern.Reference.GetBalanceAfterWithdrawals

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- ABI and preset arguments of
`lantern_get_balance_after_withdrawals(state, validator_index, withdrawals, out)`. -/
structure Args where
  preset : Preset
  state : Nat
  validator_index : Nat
  withdrawals : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Pointer arguments in core ABI order (`state`, `validator_index`, `withdrawals`, `out`). -/
def argsList (a : Args) : List Nat :=
  [a.state, a.validator_index, a.withdrawals, a.out]

/-- Map `Lantern.Models.Preset` to `EthLib.Consensus.Preset`. -/
def toEthLibPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => EthLib.Consensus.Preset.mainnet
  | .minimal => EthLib.Consensus.Preset.minimal

/-- Byte offset of `BeaconState.balances` `PartRef` (`BeaconState_balances` in
`include/lantern.inc`), invariant across all forks (`phase0`..`gloas`). -/
def balancesOffset : Preset → Nat
  | .mainnet => 0x80138
  | .minimal => 0x1138

/-- Minimum fixed-part byte size of a valid `BeaconState` (`phase0` fixed size,
covering `BeaconState.balances` `PartRef`). -/
def beaconStateMinBytes : Preset → Nat
  | .mainnet => 0x2901e8
  | .minimal => 0x1be8

/-- Byte offset of the `balances` part within the `BeaconState` buffer. -/
def balancesPartOffset (m : Memory) (a : Args) : Nat :=
  u64At m (a.state + balancesOffset a.preset)

/-- Number of entries in `state.balances` (`PartRef.count` at `balancesOffset + 8`). -/
def balancesCount (m : Memory) (a : Args) : Nat :=
  u64At m (a.state + balancesOffset a.preset + 8)

/-- Address of `state.balances[i]` in memory. -/
def balanceAddr (m : Memory) (a : Args) (i : Nat) : Nat :=
  a.state + balancesPartOffset m a + 8 * i

/-- Target validator index read from `*validator_index`. -/
def targetValidatorIndex (m : Memory) (a : Args) : Nat :=
  u64At m a.validator_index

/-- Target validator's balance `state.balances[validator_index]`. -/
def targetBalance (m : Memory) (a : Args) : Nat :=
  u64At m (balanceAddr m a (targetValidatorIndex m a))

/-- Stride of one `Withdrawal` entry in memory (`Withdrawal__mem = 48` bytes). -/
def withdrawalStride : Nat := 48

/-- Number of entries in `withdrawals` (`LIST_COUNT` at `withdrawals + 16`). -/
def withdrawalsCount (m : Memory) (a : Args) : Nat :=
  listCount m a.withdrawals

/-- Address of `withdrawals[i]` in memory (`LIST_FIXED = 24`). -/
def withdrawalAddr (a : Args) (i : Nat) : Nat :=
  a.withdrawals + 24 + i * withdrawalStride

/-- Read `withdrawals[i].validator_index` from memory (`Withdrawal_validator_index = 8`). -/
def withdrawalValidatorIndex (m : Memory) (a : Args) (i : Nat) : Nat :=
  u64At m (withdrawalAddr a i + 8)

/-- Read `withdrawals[i].amount` from memory (`Withdrawal_amount = 40`). -/
def withdrawalAmount (m : Memory) (a : Args) (i : Nat) : Nat :=
  u64At m (withdrawalAddr a i + 40)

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

/-- Read entry `i` of a `Withdrawals` list at `w` into `EthLib.Consensus.Withdrawal`. -/
def withdrawalAt (m : Memory) (w i : Nat) : EthLib.Consensus.Withdrawal where
  index := UInt64.ofNat (u64At m (w + 24 + i * withdrawalStride))
  validatorIndex := UInt64.ofNat (u64At m (w + 24 + i * withdrawalStride + 8))
  address := Vector.ofFn fun j : Fin 20 => byteAt m (w + 24 + i * withdrawalStride + 16 + j.val)
  amount := UInt64.ofNat (u64At m (w + 24 + i * withdrawalStride + 40))

/-- Read the `Withdrawals` array at `w` from memory. -/
def withdrawalsAt (m : Memory) (w : Nat) : Array EthLib.Consensus.Withdrawal :=
  Array.ofFn fun i : Fin (listCount m w) => withdrawalAt m w i.val

/-- Construct an `EthLib.Consensus.BeaconState (toEthLibPreset p) .glamsterdam` from
memory at `a`, populating `balances` from the `balances` `PartRef`. -/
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
  validators := .ofData #[] (by rfl)
  balances := ⟨Array.ofFn fun i : Fin (u64At m (a + balancesOffset p + 8)) =>
    UInt64.ofNat (u64At m (a + u64At m (a + balancesOffset p) + 8 * i.val)), by rfl⟩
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

private theorem stateAt_balances (p : Preset) (m : Memory) (a : Nat) :
    (stateAt p m a).balances.data =
      Array.ofFn fun i : Fin (u64At m (a + balancesOffset p + 8)) =>
        UInt64.ofNat (u64At m (a + u64At m (a + balancesOffset p) + 8 * i.val)) := rfl

/-- Checked withdrawal sum loop over `rem` remaining entries starting at index `idx`. -/
def withdrawnSumLoop (m : Memory) (a : Args) (acc : Nat) :
    Nat → Nat → Except EthLib.Base.ArithError Nat
  | 0, _ => .ok acc
  | rem + 1, idx =>
    if withdrawalValidatorIndex m a idx = targetValidatorIndex m a then
      let sum := acc + withdrawalAmount m a idx
      if sum < 2 ^ 64 then
        withdrawnSumLoop m a sum rem (idx + 1)
      else
        .error .overflow
    else
      withdrawnSumLoop m a acc rem (idx + 1)

/-- Checked total withdrawn amount for `targetValidatorIndex m a` across `withdrawals`. -/
def expectedWithdrawn (m : Memory) (a : Args) : Except EthLib.Base.ArithError Nat :=
  withdrawnSumLoop m a 0 (withdrawalsCount m a) 0

/-- EthLib-backed reference call `EthLib.Consensus.getBalanceAfterWithdrawals`. -/
def expectedBalance (m : Memory) (a : Args) : Except EthLib.Consensus.AccessorError EthLib.Consensus.Gwei :=
  EthLib.Consensus.getBalanceAfterWithdrawals
    (stateAt a.preset m a.state)
    (UInt64.ofNat (targetValidatorIndex m a))
    (withdrawalsAt m a.withdrawals)

theorem getBalance_stateAt_eq {m : Memory} {a : Args}
    (hlt : targetValidatorIndex m a < balancesCount m a) :
    EthLib.Consensus.getBalance (stateAt a.preset m a.state) (UInt64.ofNat (targetValidatorIndex m a)) =
      .ok (UInt64.ofNat (targetBalance m a)) := by
  have hidx_lt : targetValidatorIndex m a < 2 ^ 64 := u64At_lt m _
  have hidxNat : (UInt64.ofNat (targetValidatorIndex m a)).toNat = targetValidatorIndex m a :=
    UInt64.toNat_ofNat_of_lt' hidx_lt
  have hgetElem : (stateAt a.preset m a.state).balances.data[(UInt64.ofNat (targetValidatorIndex m a)).toNat]? =
      some (UInt64.ofNat (targetBalance m a)) := by
    rw [stateAt_balances]
    have hinside : (UInt64.ofNat (targetValidatorIndex m a)).toNat <
        (Array.ofFn fun i : Fin (u64At m (a.state + balancesOffset a.preset + 8)) =>
          UInt64.ofNat (u64At m (a.state + u64At m (a.state + balancesOffset a.preset) + 8 * i.val))).size := by
      rw [Array.size_ofFn, hidxNat]; exact hlt
    rw [Array.getElem?_eq_getElem hinside]
    simp only [Array.getElem_ofFn, hidxNat, targetBalance, balanceAddr, balancesPartOffset]
  unfold EthLib.Consensus.getBalance
  rw [hgetElem]

private theorem list_foldlM_drop_eq {m : Memory} {a : Args} (acc : Nat) (hacc : acc < 2 ^ 64) :
    ∀ (rem idx : Nat), idx + rem = withdrawalsCount m a →
      List.foldlM
        (fun (sum : EthLib.Consensus.Gwei) (withdrawal : EthLib.Consensus.Withdrawal) =>
          if withdrawal.validatorIndex = UInt64.ofNat (targetValidatorIndex m a) then
            EthLib.Consensus.liftArith (EthLib.Base.Uint64.addChecked sum withdrawal.amount)
          else pure sum)
        (UInt64.ofNat acc)
        ((List.ofFn fun i : Fin (withdrawalsCount m a) => withdrawalAt m a.withdrawals i.val).drop idx) =
      ((withdrawnSumLoop m a acc rem idx).mapError EthLib.Consensus.AccessorError.arith).map UInt64.ofNat
  | 0, idx, hsum => by
    have hlen : (List.ofFn fun i : Fin (withdrawalsCount m a) =>
        withdrawalAt m a.withdrawals i.val).length ≤ idx := by
      rw [List.length_ofFn]; omega
    rw [List.drop_of_length_le hlen]
    rfl
  | rem + 1, idx, hsum => by
    have hidx_lt : idx < (List.ofFn fun i : Fin (withdrawalsCount m a) =>
        withdrawalAt m a.withdrawals i.val).length := by
      rw [List.length_ofFn]; omega
    rw [List.drop_eq_getElem_cons hidx_lt]
    simp only [List.foldlM_cons, List.getElem_ofFn]
    have hvi_lt : withdrawalValidatorIndex m a idx < 2 ^ 64 := u64At_lt m _
    have hti_lt : targetValidatorIndex m a < 2 ^ 64 := u64At_lt m _
    have hamt_lt : withdrawalAmount m a idx < 2 ^ 64 := u64At_lt m _
    have hvi_eq : (withdrawalAt m a.withdrawals idx).validatorIndex =
        UInt64.ofNat (withdrawalValidatorIndex m a idx) := rfl
    have hamt_eq : (withdrawalAt m a.withdrawals idx).amount =
        UInt64.ofNat (withdrawalAmount m a idx) := rfl
    rw [hvi_eq, hamt_eq]
    by_cases heq : withdrawalValidatorIndex m a idx = targetValidatorIndex m a
    · simp only [heq, ↓reduceIte, withdrawnSumLoop]
      have haccNat : (UInt64.ofNat acc).toNat = acc := UInt64.toNat_ofNat_of_lt' hacc
      have hamtNat : (UInt64.ofNat (withdrawalAmount m a idx)).toNat = withdrawalAmount m a idx :=
        UInt64.toNat_ofNat_of_lt' hamt_lt
      by_cases hov : acc + withdrawalAmount m a idx < 2 ^ 64
      · have hsum_lt : (UInt64.ofNat acc).toNat +
            (UInt64.ofNat (withdrawalAmount m a idx)).toNat < 2 ^ 64 := by
          rw [haccNat, hamtNat]; exact hov
        have hadd : EthLib.Base.Uint64.addChecked (UInt64.ofNat acc)
            (UInt64.ofNat (withdrawalAmount m a idx)) =
            .ok (UInt64.ofNat acc + UInt64.ofNat (withdrawalAmount m a idx)) := by
          unfold EthLib.Base.Uint64.addChecked
          simp only [hsum_lt, ↓reduceIte]
        have hsum_u64 : UInt64.ofNat acc + UInt64.ofNat (withdrawalAmount m a idx) =
            UInt64.ofNat (acc + withdrawalAmount m a idx) := by
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_add, haccNat, hamtNat, Nat.mod_eq_of_lt hov,
            UInt64.toNat_ofNat_of_lt' hov]
        simp only [EthLib.Consensus.liftArith, Except.mapError, hadd, bind, Except.bind, hsum_u64,
          hov, ↓reduceIte]
        exact list_foldlM_drop_eq (acc + withdrawalAmount m a idx) hov rem (idx + 1) (by omega)
      · have hsum_ge : ¬((UInt64.ofNat acc).toNat +
            (UInt64.ofNat (withdrawalAmount m a idx)).toNat < 2 ^ 64) := by
          rw [haccNat, hamtNat]; exact hov
        have hadd : EthLib.Base.Uint64.addChecked (UInt64.ofNat acc)
            (UInt64.ofNat (withdrawalAmount m a idx)) = .error .overflow := by
          unfold EthLib.Base.Uint64.addChecked
          simp only [hsum_ge, ↓reduceIte]
        simp only [EthLib.Consensus.liftArith, Except.mapError, hadd, bind, Except.bind, hov,
          ↓reduceIte, Except.map]
    · have hne : UInt64.ofNat (withdrawalValidatorIndex m a idx) ≠
          UInt64.ofNat (targetValidatorIndex m a) := by
        intro h
        apply heq
        have := congrArg UInt64.toNat h
        rwa [UInt64.toNat_ofNat_of_lt' hvi_lt, UInt64.toNat_ofNat_of_lt' hti_lt] at this
      simp only [hne, ↓reduceIte, withdrawnSumLoop, heq, pure, Except.pure, bind, Except.bind]
      exact list_foldlM_drop_eq acc hacc rem (idx + 1) (by omega)

theorem expectedWithdrawn_foldlM_eq (m : Memory) (a : Args) :
    Array.foldlM
      (fun (sum : EthLib.Consensus.Gwei) (withdrawal : EthLib.Consensus.Withdrawal) =>
        if withdrawal.validatorIndex = UInt64.ofNat (targetValidatorIndex m a) then
          EthLib.Consensus.liftArith (EthLib.Base.Uint64.addChecked sum withdrawal.amount)
        else pure sum)
      (0 : EthLib.Consensus.Gwei)
      (withdrawalsAt m a.withdrawals) =
    ((expectedWithdrawn m a).mapError EthLib.Consensus.AccessorError.arith).map UInt64.ofNat := by
  rw [← Array.foldlM_toList, withdrawalsAt, Array.toList_ofFn]
  have hzero : (0 : EthLib.Consensus.Gwei) = UInt64.ofNat 0 := rfl
  rw [hzero]
  unfold expectedWithdrawn
  have h := list_foldlM_drop_eq (m := m) (a := a) 0 (by decide) (withdrawalsCount m a) 0 (Nat.zero_add _)
  dsimp only [withdrawalsCount] at h ⊢
  simpa only [List.drop_zero] using h

theorem withdrawnSumLoop_lt {m : Memory} {a : Args} {acc rem idx w : Nat}
    (hacc : acc < 2 ^ 64)
    (hw : withdrawnSumLoop m a acc rem idx = .ok w) : w < 2 ^ 64 := by
  induction rem generalizing acc idx with
  | zero =>
    simp only [withdrawnSumLoop, Except.ok.injEq] at hw
    omega
  | succ rem ih =>
    unfold withdrawnSumLoop at hw
    by_cases heq : withdrawalValidatorIndex m a idx = targetValidatorIndex m a
    · simp only [heq, ↓reduceIte] at hw
      by_cases hov : acc + withdrawalAmount m a idx < 2 ^ 64
      · simp only [hov, ↓reduceIte] at hw
        exact ih hov hw
      · simp only [hov, ↓reduceIte] at hw
        cases hw
    · simp only [heq, ↓reduceIte] at hw
      exact ih hacc hw

theorem expectedBalance_eq_ok {m : Memory} {a : Args} {w : Nat}
    (hlt : targetValidatorIndex m a < balancesCount m a)
    (hw : expectedWithdrawn m a = .ok w)
    (hle : w ≤ targetBalance m a) :
    expectedBalance m a = .ok (UInt64.ofNat (targetBalance m a - w)) := by
  have hw_lt : w < 2 ^ 64 := withdrawnSumLoop_lt (by decide) hw
  have hbal_lt : targetBalance m a < 2 ^ 64 := u64At_lt m _
  have hwNat : (UInt64.ofNat w).toNat = w := UInt64.toNat_ofNat_of_lt' hw_lt
  have hbalNat : (UInt64.ofNat (targetBalance m a)).toNat = targetBalance m a :=
    UInt64.toNat_ofNat_of_lt' hbal_lt
  have hle_u64 : UInt64.ofNat w ≤ UInt64.ofNat (targetBalance m a) := by
    rw [UInt64.le_iff_toNat_le, hwNat, hbalNat]; exact hle
  have hsub : EthLib.Base.Uint64.subChecked (UInt64.ofNat (targetBalance m a)) (UInt64.ofNat w) =
      .ok (UInt64.ofNat (targetBalance m a) - UInt64.ofNat w) := by
    unfold EthLib.Base.Uint64.subChecked
    simp only [hle_u64, ↓reduceIte]
  have hdiff_lt : targetBalance m a - w < 2 ^ 64 := by omega
  have hdiff : UInt64.ofNat (targetBalance m a) - UInt64.ofNat w =
      UInt64.ofNat (targetBalance m a - w) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ hle_u64, hbalNat, hwNat,
      UInt64.toNat_ofNat_of_lt' hdiff_lt]
  unfold expectedBalance EthLib.Consensus.getBalanceAfterWithdrawals
  rw [getBalance_stateAt_eq hlt, expectedWithdrawn_foldlM_eq, hw]
  simp only [bind, Except.bind, Except.mapError, Except.map, EthLib.Consensus.liftArith, hsub, hdiff]

theorem expectedBalance_eq_sum_overflow {m : Memory} {a : Args}
    (hlt : targetValidatorIndex m a < balancesCount m a)
    (hov : expectedWithdrawn m a = .error .overflow) :
    expectedBalance m a = .error (.arith .overflow) := by
  unfold expectedBalance EthLib.Consensus.getBalanceAfterWithdrawals
  rw [getBalance_stateAt_eq hlt, expectedWithdrawn_foldlM_eq, hov]
  rfl

theorem expectedBalance_eq_underflow {m : Memory} {a : Args} {w : Nat}
    (hlt : targetValidatorIndex m a < balancesCount m a)
    (hw : expectedWithdrawn m a = .ok w)
    (hgt : targetBalance m a < w) :
    expectedBalance m a = .error (.arith (.underflow (UInt64.ofNat (targetBalance m a)) (UInt64.ofNat w))) := by
  have hw_lt : w < 2 ^ 64 := withdrawnSumLoop_lt (by decide) hw
  have hbal_lt : targetBalance m a < 2 ^ 64 := u64At_lt m _
  have hwNat : (UInt64.ofNat w).toNat = w := UInt64.toNat_ofNat_of_lt' hw_lt
  have hbalNat : (UInt64.ofNat (targetBalance m a)).toNat = targetBalance m a :=
    UInt64.toNat_ofNat_of_lt' hbal_lt
  have hnle : ¬(UInt64.ofNat w ≤ UInt64.ofNat (targetBalance m a)) := by
    rw [UInt64.le_iff_toNat_le, hwNat, hbalNat]; omega
  have hsub : EthLib.Base.Uint64.subChecked (UInt64.ofNat (targetBalance m a)) (UInt64.ofNat w) =
      .error (.underflow (UInt64.ofNat (targetBalance m a)) (UInt64.ofNat w)) := by
    unfold EthLib.Base.Uint64.subChecked
    simp only [hnle, ↓reduceIte]
  unfold expectedBalance EthLib.Consensus.getBalanceAfterWithdrawals
  rw [getBalance_stateAt_eq hlt, expectedWithdrawn_foldlM_eq, hw]
  simp only [bind, Except.bind, Except.mapError, Except.map, EthLib.Consensus.liftArith, hsub]

/-- Caller must:
- `state` is an 8-byte aligned, non-wrapping `BeaconState` buffer covering its fixed part
  (`Fits state (beaconStateMinBytes a.preset)`), with an 8-byte aligned, non-wrapping
  `balances` part (`balancesPartOffset m a % 8 = 0`,
  `beaconStateMinBytes a.preset ≤ balancesPartOffset m a`,
  `Fits (a.state + balancesPartOffset m a) (8 * balancesCount m a)`).
- `validator_index` is an 8-byte aligned, non-wrapping `u64` pointer
  (`a.validator_index % 8 = 0`, `Fits a.validator_index 8`) with
  `targetValidatorIndex m a < balancesCount m a`.
- `withdrawals` is an 8-byte aligned, non-wrapping `Withdrawals` value
  (`a.withdrawals % 8 = 0`, `Fits a.withdrawals (withdrawalsBytes m a.withdrawals)`).
- `out` is an 8-byte aligned, non-wrapping `u64` output pointer
  (`a.out % 8 = 0`, `Fits a.out 8`), byte-disjoint from `state`, `state.balances`,
  `validator_index`, and `withdrawals`. -/
def entry (m : Memory) (a : Args) : Prop :=
  a.state % 8 = 0 ∧ Fits a.state (beaconStateMinBytes a.preset) ∧
  balancesPartOffset m a % 8 = 0 ∧ beaconStateMinBytes a.preset ≤ balancesPartOffset m a ∧
  Fits (a.state + balancesPartOffset m a) (8 * balancesCount m a) ∧
  a.validator_index % 8 = 0 ∧ Fits a.validator_index 8 ∧
  targetValidatorIndex m a < balancesCount m a ∧
  a.withdrawals % 8 = 0 ∧ Fits a.withdrawals (withdrawalsBytes m a.withdrawals) ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧
  Apart a.out 8 a.state (beaconStateMinBytes a.preset) ∧
  Apart a.out 8 (a.state + balancesPartOffset m a) (8 * balancesCount m a) ∧
  Apart a.out 8 a.validator_index 8 ∧
  Apart a.out 8 a.withdrawals (withdrawalsBytes m a.withdrawals)

/-- Declared readable footprint: `state` fixed prefix, `state.balances` array,
`validator_index`, and `withdrawals`. -/
def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state (beaconStateMinBytes a.preset) p ∨
  Within (a.state + balancesPartOffset m a) (8 * balancesCount m a) p ∨
  Within a.validator_index 8 p ∨
  Within a.withdrawals (withdrawalsBytes m a.withdrawals) p

/-- Declared writable footprint: the 8-byte `out` buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

/-- Reference behaviour matching
`EthLib.Consensus.getBalanceAfterWithdrawals`:
- On success (`balance ≥ withdrawn`), returns `LANTERN_OK` (`0`) and writes `balance - withdrawn`
  as an 8-byte little-endian `u64` to `out`.
- On withdrawal sum overflow or underflow (`withdrawn > balance`), returns
  `LANTERN_INVALID_OVERFLOW` (`4`). -/
def resultOf (res : Except EthLib.Consensus.AccessorError EthLib.Consensus.Gwei)
    (status : Nat) (m' : Memory) (out : Nat) : Prop :=
  (∀ outVal, res = .ok outVal → status = Status.OK ∧ HoldsU64 m' out outVal.toNat) ∧
  (∀ e, res = .error e →
    (e = .arith .overflow ∨ ∃ x y, e = .arith (.underflow x y)) ∧
    status = Status.INVALID_OVERFLOW)

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  resultOf (expectedBalance m a) status m' a.out

theorem result_ok {m : Memory} {a : Args} {status : Nat} {m' : Memory} {w : Nat}
    (hlt : targetValidatorIndex m a < balancesCount m a)
    (hw : expectedWithdrawn m a = .ok w)
    (hle : w ≤ targetBalance m a) :
    result m a status m' ↔
      status = Status.OK ∧ HoldsU64 m' a.out (targetBalance m a - w) := by
  unfold result resultOf
  rw [expectedBalance_eq_ok hlt hw hle]
  have hdiff_lt : targetBalance m a - w < 2 ^ 64 := by
    have := u64At_lt m (balanceAddr m a (targetValidatorIndex m a))
    change targetBalance m a < 2 ^ 64 at this
    omega
  constructor
  · intro ⟨h1, _⟩
    have h := h1 (UInt64.ofNat (targetBalance m a - w)) rfl
    rwa [UInt64.toNat_ofNat_of_lt' hdiff_lt] at h
  · intro h
    refine ⟨fun v hv => ?_, fun e he => by cases he⟩
    cases hv
    rwa [UInt64.toNat_ofNat_of_lt' hdiff_lt]

theorem result_sum_overflow {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hlt : targetValidatorIndex m a < balancesCount m a)
    (hov : expectedWithdrawn m a = .error .overflow) :
    result m a status m' ↔ status = Status.INVALID_OVERFLOW := by
  unfold result resultOf
  rw [expectedBalance_eq_sum_overflow hlt hov]
  constructor
  · intro ⟨_, h2⟩
    exact (h2 (.arith .overflow) rfl).2
  · intro h
    refine ⟨fun v hv => (by cases hv), fun e he => ?_⟩
    cases he
    exact ⟨Or.inl rfl, h⟩

theorem result_underflow {m : Memory} {a : Args} {status : Nat} {m' : Memory} {w : Nat}
    (hlt : targetValidatorIndex m a < balancesCount m a)
    (hw : expectedWithdrawn m a = .ok w)
    (hgt : targetBalance m a < w) :
    result m a status m' ↔ status = Status.INVALID_OVERFLOW := by
  unfold result resultOf
  rw [expectedBalance_eq_underflow hlt hw hgt]
  constructor
  · intro ⟨_, h2⟩
    exact (h2 (.arith (.underflow (UInt64.ofNat (targetBalance m a)) (UInt64.ofNat w))) rfl).2
  · intro h
    refine ⟨fun v hv => (by cases hv), fun e he => ?_⟩
    cases he
    exact ⟨Or.inr ⟨UInt64.ofNat (targetBalance m a), UInt64.ofNat w, rfl⟩, h⟩

/-- Function contract for `lantern_get_balance_after_withdrawals` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_get_balance_after_withdrawals"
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

theorem withdrawnSumLoop_error_eq {m : Memory} {a : Args} {acc rem idx e}
    (herr : withdrawnSumLoop m a acc rem idx = .error e) : e = .overflow := by
  induction rem generalizing acc idx with
  | zero => simp [withdrawnSumLoop] at herr
  | succ rem ih =>
    unfold withdrawnSumLoop at herr
    by_cases h1 : withdrawalValidatorIndex m a idx = targetValidatorIndex m a
    · simp only [h1, ↓reduceIte] at herr
      by_cases h2 : acc + withdrawalAmount m a idx < 2 ^ 64
      · simp only [h2, ↓reduceIte] at herr
        exact ih herr
      · simp only [h2, ↓reduceIte] at herr
        cases herr; rfl
    · simp only [h1, ↓reduceIte] at herr
      exact ih herr

private theorem result_match_ne_tooSmall
    (res : Except EthLib.Consensus.AccessorError EthLib.Consensus.Gwei)
    (s : Nat) (m' : Memory) (out : Nat) :
    resultOf res s m' out → s ≠ Status.BUFFER_TOO_SMALL := by
  unfold resultOf
  cases res with
  | ok v => intro h; rw [(h.1 v rfl).1]; decide
  | error e => intro h; rw [(h.2 e rfl).2]; decide

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _
  dsimp only [spec, result]
  exact result_match_ne_tooSmall (expectedBalance m a) s m' a.out

theorem spec_result_ok {m : Memory} {a : Args} {status : Nat} {m' : Memory} {w : Nat}
    (hlt : targetValidatorIndex m a < balancesCount m a)
    (hw : expectedWithdrawn m a = .ok w)
    (hle : w ≤ targetBalance m a) :
    spec.result m a status m' ↔
      status = Status.OK ∧ HoldsU64 m' a.out (targetBalance m a - w) := by
  dsimp only [spec]
  exact result_ok hlt hw hle

theorem spec_result_sum_overflow {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hlt : targetValidatorIndex m a < balancesCount m a)
    (hov : expectedWithdrawn m a = .error .overflow) :
    spec.result m a status m' ↔ status = Status.INVALID_OVERFLOW := by
  dsimp only [spec]
  exact result_sum_overflow hlt hov

theorem spec_result_underflow {m : Memory} {a : Args} {status : Nat} {m' : Memory} {w : Nat}
    (hlt : targetValidatorIndex m a < balancesCount m a)
    (hw : expectedWithdrawn m a = .ok w)
    (hgt : targetBalance m a < w) :
    spec.result m a status m' ↔ status = Status.INVALID_OVERFLOW := by
  dsimp only [spec]
  exact result_underflow hlt hw hgt

private theorem except_cases_aux (P : Prop) (res : Except ArithError Nat)
    (h_err : ∀ e, res = .error e → P) (h_ok : ∀ w, res = .ok w → P) : P := by
  cases res with
  | error e => exact h_err e rfl
  | ok w => exact h_ok w rfl

theorem spec_result_of_cases {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hlt : targetValidatorIndex m a < balancesCount m a)
    (h_err : expectedWithdrawn m a = .error .overflow → status = Status.INVALID_OVERFLOW)
    (h_ok : ∀ w, expectedWithdrawn m a = .ok w → w ≤ targetBalance m a →
      status = Status.OK ∧ HoldsU64 m' a.out (targetBalance m a - w))
    (h_udf : ∀ w, expectedWithdrawn m a = .ok w → targetBalance m a < w →
      status = Status.INVALID_OVERFLOW) :
    spec.result m a status m' :=
  except_cases_aux (spec.result m a status m') (expectedWithdrawn m a)
    (fun _ herr =>
      let he := withdrawnSumLoop_error_eq herr
      (spec_result_sum_overflow (status := status) (m' := m') hlt (he ▸ herr)).mpr (h_err (he ▸ herr)))
    (fun w hw =>
      (Nat.lt_or_ge (targetBalance m a) w).elim
        (fun hgt => (spec_result_underflow (status := status) (m' := m') hlt hw hgt).mpr (h_udf w hw hgt))
        (fun hle => (spec_result_ok (status := status) (m' := m') hlt hw hle).mpr (h_ok w hw hle)))

end Lantern.Reference.GetBalanceAfterWithdrawals
