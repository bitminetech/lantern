import EthLib.Consensus.Transition.Withdrawals
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_get_builder_balance_after_withdrawals` (`docs/reference/block-processing.md`,
`EthLib.Consensus.getBuilderBalanceAfterWithdrawals`).

Role: L1. Leaf function (`gloas` × `mainnet`/`minimal`).
Arguments: `(state, builder_index, withdrawals, out)` where `state` points to a
`BeaconState` (`gloas`) buffer, `builder_index` points to an 8-byte `u64` builder
index, `withdrawals` points to a `Withdrawals` list value, and `out` points to an
8-byte `u64` output buffer.
Checks `builder_index < state.builders.count` first (returning
`LANTERN_INVALID_VALIDATOR_INDEX` = `31` without touching `out` otherwise), then sums
`withdrawal.amount` over entries with
`withdrawal.validator_index == (builder_index ||| BUILDER_INDEX_FLAG)` (returning
`LANTERN_INVALID_OVERFLOW` = `4` without touching `out` if the running sum reaches
`2^64`), and otherwise writes `saturatingSub state.builders[builder_index].balance sum`
to `out` and returns `LANTERN_OK` (`0`).
-/
namespace Lantern.Reference.GetBuilderBalanceAfterWithdrawals

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- ABI and preset arguments of
`lantern_get_builder_balance_after_withdrawals(state, builder_index, withdrawals, out)`. -/
structure Args where
  preset : Preset
  state : Nat
  builderIndex : Nat
  withdrawals : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Pointer arguments in core ABI order (`state`, `builder_index`, `withdrawals`, `out`). -/
def argsList (a : Args) : List Nat :=
  [a.state, a.builderIndex, a.withdrawals, a.out]

/-- Map `Lantern.Models.Preset` to `EthLib.Consensus.Preset`. -/
def toEthLibPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => EthLib.Consensus.Preset.mainnet
  | .minimal => EthLib.Consensus.Preset.minimal

/-- Byte offset of `BeaconState.builders` `PartRef` (`gloas`, `include/types.inc`). -/
def buildersOffset : Preset → Nat
  | .mainnet => 0x29c4f8
  | .minimal => 0x2978

/-- Byte offset of `BeaconState.builders.count` (`gloas`). -/
def buildersCountOffset (p : Preset) : Nat :=
  buildersOffset p + 8

/-- Minimum fixed-part byte span of `BeaconState` covering `builders`. -/
def beaconStateMinBytes (p : Preset) : Nat :=
  buildersCountOffset p + 8

/-- Size in bytes of one `Builder` record (`Builder__mem` in `include/types.inc`). -/
def builderMemBytes : Nat := 0x60

/-- Byte offset of `Builder.balance` within `Builder`. -/
def builderBalanceOffset : Nat := 0x48

/-- `BUILDER_INDEX_FLAG` (`1 << 40`, `include/lantern.inc`). -/
def builderIndexFlag : Nat := 2 ^ 40

/-- Stride of one `Withdrawal` entry in memory (`Withdrawal__mem = 48` bytes). -/
def withdrawalStride : Nat := 48

/-- Read `*builder_index` from memory. -/
def builderIndexVal (m : Memory) (a : Args) : Nat :=
  u64At m a.builderIndex

/-- Validator-index encoding of `*builder_index` (`builder_index ||| BUILDER_INDEX_FLAG`). -/
def namedValidatorIndex (m : Memory) (a : Args) : Nat :=
  (builderIndexVal m a) ||| builderIndexFlag

/-- Byte offset of the `builders` part within the `BeaconState` buffer. -/
def buildersPartOffset (m : Memory) (a : Args) : Nat :=
  u64At m (a.state + buildersOffset a.preset)

/-- Number of builders in `state.builders` (`PartRef.count`). -/
def buildersCount (m : Memory) (a : Args) : Nat :=
  u64At m (a.state + buildersCountOffset a.preset)

/-- Address of `state.builders[i]` in memory. -/
def builderAddr (m : Memory) (a : Args) (i : Nat) : Nat :=
  a.state + buildersPartOffset m a + builderMemBytes * i

/-- Read `state.builders[i].balance` from memory. -/
def builderBalance (m : Memory) (a : Args) (i : Nat) : Nat :=
  u64At m (builderAddr m a i + builderBalanceOffset)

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

theorem namedValidatorIndex_lt (m : Memory) (a : Args) : namedValidatorIndex m a < 2 ^ 64 := by
  unfold namedValidatorIndex builderIndexFlag
  exact Nat.or_lt_two_pow (u64At_lt m a.builderIndex) (by decide)

theorem namedValidatorIndex_eq_ethlib (m : Memory) (a : Args) :
    UInt64.ofNat (namedValidatorIndex m a) =
      EthLib.Consensus.convertBuilderIndexToValidatorIndex (UInt64.ofNat (builderIndexVal m a)) := by
  unfold EthLib.Consensus.convertBuilderIndexToValidatorIndex EthLib.Consensus.BUILDER_INDEX_FLAG
    namedValidatorIndex builderIndexFlag
  apply UInt64.toNat_inj.mp
  have hbi : builderIndexVal m a < 2 ^ 64 := u64At_lt m a.builderIndex
  have hni : (builderIndexVal m a) ||| 2 ^ 40 < 2 ^ 64 :=
    Nat.or_lt_two_pow hbi (by decide)
  have hflag : (2 ^ 40 : UInt64).toNat = 2 ^ 40 := by decide
  rw [UInt64.toNat_ofNat_of_lt' hni, UInt64.toNat_or, UInt64.toNat_ofNat_of_lt' hbi, hflag]

private def dummyBuilder : EthLib.Consensus.Builder where
  pubkey := ⟨Vector.replicate 48 0⟩
  version := 0
  executionAddress := Vector.replicate 20 0
  balance := 0
  depositEpoch := 0
  withdrawableEpoch := 0

/-- Construct an `EthLib.Consensus.Builder` from memory at `state.builders[i]`. -/
private def builderAt (p : Preset) (m : Memory) (a : Nat) (i : Nat) :
    EthLib.Consensus.Builder :=
  { dummyBuilder with
    balance := UInt64.ofNat
      (u64At m (a + u64At m (a + buildersOffset p) + builderMemBytes * i + builderBalanceOffset)) }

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
memory at `a`, populating `builders` from the `builders` `PartRef`. -/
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

private theorem stateAt_builders (p : Preset) (m : Memory) (a : Nat) :
    ((stateAt p m a).builders (by decide)).data =
      Array.ofFn fun i : Fin (u64At m (a + buildersCountOffset p)) => builderAt p m a i.val := rfl

theorem getBuilder_stateAt_none {m : Memory} {a : Args}
    (hge : buildersCount m a ≤ builderIndexVal m a) :
    EthLib.Consensus.getBuilder (stateAt a.preset m a.state) (by decide)
      (UInt64.ofNat (builderIndexVal m a)) =
      .error (.builderIndexOutOfRange (UInt64.ofNat (builderIndexVal m a))) := by
  have hidx_lt : builderIndexVal m a < 2 ^ 64 := u64At_lt m _
  have hidxNat : (UInt64.ofNat (builderIndexVal m a)).toNat = builderIndexVal m a :=
    UInt64.toNat_ofNat_of_lt' hidx_lt
  have hgetElem : ((stateAt a.preset m a.state).builders (by decide)).data[(UInt64.ofNat (builderIndexVal m a)).toNat]? =
      none := by
    rw [stateAt_builders, Array.getElem?_eq_none_iff, Array.size_ofFn, hidxNat]
    exact hge
  unfold EthLib.Consensus.getBuilder
  rw [hgetElem]

theorem getBuilder_stateAt_some {m : Memory} {a : Args}
    (hlt : builderIndexVal m a < buildersCount m a) :
    EthLib.Consensus.getBuilder (stateAt a.preset m a.state) (by decide)
      (UInt64.ofNat (builderIndexVal m a)) =
      .ok (builderAt a.preset m a.state (builderIndexVal m a)) := by
  have hidx_lt : builderIndexVal m a < 2 ^ 64 := u64At_lt m _
  have hidxNat : (UInt64.ofNat (builderIndexVal m a)).toNat = builderIndexVal m a :=
    UInt64.toNat_ofNat_of_lt' hidx_lt
  have hinside : (UInt64.ofNat (builderIndexVal m a)).toNat <
      (Array.ofFn fun i : Fin (u64At m (a.state + buildersCountOffset a.preset)) =>
        builderAt a.preset m a.state i.val).size := by
    rw [Array.size_ofFn, hidxNat]; exact hlt
  have hgetElem : ((stateAt a.preset m a.state).builders (by decide)).data[(UInt64.ofNat (builderIndexVal m a)).toNat]? =
      some (builderAt a.preset m a.state (builderIndexVal m a)) := by
    rw [stateAt_builders, Array.getElem?_eq_getElem hinside]
    simp only [Array.getElem_ofFn, hidxNat]
  unfold EthLib.Consensus.getBuilder
  rw [hgetElem]

/-- Checked withdrawal sum loop over `rem` remaining entries starting at index `idx`. -/
def withdrawnSumLoop (m : Memory) (a : Args) (acc : Nat) :
    Nat → Nat → Except EthLib.Base.ArithError Nat
  | 0, _ => .ok acc
  | rem + 1, idx =>
    if withdrawalValidatorIndex m a idx = namedValidatorIndex m a then
      let sum := acc + withdrawalAmount m a idx
      if sum < 2 ^ 64 then
        withdrawnSumLoop m a sum rem (idx + 1)
      else
        .error .overflow
    else
      withdrawnSumLoop m a acc rem (idx + 1)

/-- Checked total withdrawn amount for `namedValidatorIndex m a` across `withdrawals`. -/
def expectedWithdrawn (m : Memory) (a : Args) : Except EthLib.Base.ArithError Nat :=
  withdrawnSumLoop m a 0 (withdrawalsCount m a) 0

/-- Natural-number saturating subtraction `bal - w` (or `0` if `bal ≤ w`). -/
def saturatingSubNat (bal w : Nat) : Nat :=
  if w < bal then bal - w else 0

/-- EthLib-backed reference call `EthLib.Consensus.getBuilderBalanceAfterWithdrawals`,
validating `getBuilder` upfront so out-of-range `builder_index` returns `INVALID_VALIDATOR_INDEX`
without scanning `withdrawals`. -/
def expectedBalance (m : Memory) (a : Args) :
    Except EthLib.Consensus.AccessorError EthLib.Consensus.Gwei := do
  let _ ← EthLib.Consensus.getBuilder (stateAt a.preset m a.state) (by decide)
    (UInt64.ofNat (builderIndexVal m a))
  EthLib.Consensus.getBuilderBalanceAfterWithdrawals
    (stateAt a.preset m a.state) (by decide)
    (UInt64.ofNat (builderIndexVal m a))
    (withdrawalsAt m a.withdrawals)

theorem expectedBalance_eq_ethlib_of_lt {m : Memory} {a : Args}
    (hlt : builderIndexVal m a < buildersCount m a) :
    expectedBalance m a =
      EthLib.Consensus.getBuilderBalanceAfterWithdrawals
        (stateAt a.preset m a.state) (by decide)
        (UInt64.ofNat (builderIndexVal m a))
        (withdrawalsAt m a.withdrawals) := by
  unfold expectedBalance
  rw [getBuilder_stateAt_some hlt]
  simp only [bind, Except.bind]

private theorem list_foldlM_drop_eq {m : Memory} {a : Args} (acc : Nat) (hacc : acc < 2 ^ 64) :
    ∀ (rem idx : Nat), idx + rem = withdrawalsCount m a →
      List.foldlM
        (fun (sum : EthLib.Consensus.Gwei) (withdrawal : EthLib.Consensus.Withdrawal) =>
          if withdrawal.validatorIndex = UInt64.ofNat (namedValidatorIndex m a) then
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
    have hni_lt : namedValidatorIndex m a < 2 ^ 64 := namedValidatorIndex_lt m a
    have hamt_lt : withdrawalAmount m a idx < 2 ^ 64 := u64At_lt m _
    have hvi_eq : (withdrawalAt m a.withdrawals idx).validatorIndex =
        UInt64.ofNat (withdrawalValidatorIndex m a idx) := rfl
    have hamt_eq : (withdrawalAt m a.withdrawals idx).amount =
        UInt64.ofNat (withdrawalAmount m a idx) := rfl
    rw [hvi_eq, hamt_eq]
    by_cases heq : withdrawalValidatorIndex m a idx = namedValidatorIndex m a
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
          UInt64.ofNat (namedValidatorIndex m a) := by
        intro h
        apply heq
        have := congrArg UInt64.toNat h
        rwa [UInt64.toNat_ofNat_of_lt' hvi_lt, UInt64.toNat_ofNat_of_lt' hni_lt] at this
      simp only [hne, ↓reduceIte, withdrawnSumLoop, heq, pure, Except.pure, bind, Except.bind]
      exact list_foldlM_drop_eq acc hacc rem (idx + 1) (by omega)

theorem expectedWithdrawn_foldlM_eq (m : Memory) (a : Args) :
    Array.foldlM
      (fun (sum : EthLib.Consensus.Gwei) (withdrawal : EthLib.Consensus.Withdrawal) =>
        if withdrawal.validatorIndex =
            EthLib.Consensus.convertBuilderIndexToValidatorIndex (UInt64.ofNat (builderIndexVal m a)) then
          EthLib.Consensus.liftArith (EthLib.Base.Uint64.addChecked sum withdrawal.amount)
        else pure sum)
      (0 : EthLib.Consensus.Gwei)
      (withdrawalsAt m a.withdrawals) =
    ((expectedWithdrawn m a).mapError EthLib.Consensus.AccessorError.arith).map UInt64.ofNat := by
  rw [← namedValidatorIndex_eq_ethlib m a]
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
    by_cases heq : withdrawalValidatorIndex m a idx = namedValidatorIndex m a
    · simp only [heq, ↓reduceIte] at hw
      by_cases hov : acc + withdrawalAmount m a idx < 2 ^ 64
      · simp only [hov, ↓reduceIte] at hw
        exact ih hov hw
      · simp only [hov, ↓reduceIte] at hw
        cases hw
    · simp only [heq, ↓reduceIte] at hw
      exact ih hacc hw

theorem withdrawnSumLoop_error_eq {m : Memory} {a : Args} {acc rem idx e}
    (herr : withdrawnSumLoop m a acc rem idx = .error e) : e = .overflow := by
  induction rem generalizing acc idx with
  | zero => simp [withdrawnSumLoop] at herr
  | succ rem ih =>
    unfold withdrawnSumLoop at herr
    by_cases h1 : withdrawalValidatorIndex m a idx = namedValidatorIndex m a
    · simp only [h1, ↓reduceIte] at herr
      by_cases h2 : acc + withdrawalAmount m a idx < 2 ^ 64
      · simp only [h2, ↓reduceIte] at herr
        exact ih herr
      · simp only [h2, ↓reduceIte] at herr
        cases herr; rfl
    · simp only [h1, ↓reduceIte] at herr
      exact ih herr

theorem expectedBalance_eq_invalid_idx {m : Memory} {a : Args}
    (hge : buildersCount m a ≤ builderIndexVal m a) :
    expectedBalance m a =
      .error (.builderIndexOutOfRange (UInt64.ofNat (builderIndexVal m a))) := by
  unfold expectedBalance
  rw [getBuilder_stateAt_none hge]
  rfl

theorem expectedBalance_eq_ethlib_of_no_overflow {m : Memory} {a : Args} {w : Nat}
    (hw : expectedWithdrawn m a = .ok w) :
    expectedBalance m a =
      EthLib.Consensus.getBuilderBalanceAfterWithdrawals
        (stateAt a.preset m a.state) (by decide)
        (UInt64.ofNat (builderIndexVal m a))
        (withdrawalsAt m a.withdrawals) := by
  by_cases hlt : builderIndexVal m a < buildersCount m a
  · exact expectedBalance_eq_ethlib_of_lt hlt
  · have hge : buildersCount m a ≤ builderIndexVal m a := Nat.le_of_not_lt hlt
    rw [expectedBalance_eq_invalid_idx hge]
    unfold EthLib.Consensus.getBuilderBalanceAfterWithdrawals
    dsimp only
    rw [expectedWithdrawn_foldlM_eq, hw]
    simp only [Except.mapError, Except.map, bind, Except.bind, getBuilder_stateAt_none hge]

theorem expectedBalance_eq_overflow {m : Memory} {a : Args}
    (hlt : builderIndexVal m a < buildersCount m a)
    (hov : expectedWithdrawn m a = .error .overflow) :
    expectedBalance m a = .error (.arith .overflow) := by
  rw [expectedBalance_eq_ethlib_of_lt hlt]
  unfold EthLib.Consensus.getBuilderBalanceAfterWithdrawals
  dsimp only
  rw [expectedWithdrawn_foldlM_eq, hov]
  rfl

theorem expectedBalance_eq_ok {m : Memory} {a : Args} {w : Nat}
    (hlt : builderIndexVal m a < buildersCount m a)
    (hw : expectedWithdrawn m a = .ok w) :
    expectedBalance m a =
      .ok (UInt64.ofNat (saturatingSubNat (builderBalance m a (builderIndexVal m a)) w)) := by
  have hw_lt : w < 2 ^ 64 := withdrawnSumLoop_lt (by decide) hw
  have hbal_lt : builderBalance m a (builderIndexVal m a) < 2 ^ 64 := u64At_lt m _
  have hwNat : (UInt64.ofNat w).toNat = w := UInt64.toNat_ofNat_of_lt' hw_lt
  have hbalNat : (UInt64.ofNat (builderBalance m a (builderIndexVal m a))).toNat =
      builderBalance m a (builderIndexVal m a) :=
    UInt64.toNat_ofNat_of_lt' hbal_lt
  have hbuilderBal : (builderAt a.preset m a.state (builderIndexVal m a)).balance =
      UInt64.ofNat (builderBalance m a (builderIndexVal m a)) := rfl
  have hsat : EthLib.Base.Uint64.saturatingSub
      (builderAt a.preset m a.state (builderIndexVal m a)).balance (UInt64.ofNat w) =
      UInt64.ofNat (saturatingSubNat (builderBalance m a (builderIndexVal m a)) w) := by
    rw [hbuilderBal]
    unfold EthLib.Base.Uint64.saturatingSub saturatingSubNat
    by_cases hlt_w : w < builderBalance m a (builderIndexVal m a)
    · have hlt_u64 : UInt64.ofNat w < UInt64.ofNat (builderBalance m a (builderIndexVal m a)) := by
        rw [UInt64.lt_iff_toNat_lt, hwNat, hbalNat]; exact hlt_w
      simp only [hlt_u64, hlt_w, ↓reduceIte]
      apply UInt64.toNat_inj.mp
      have hdiff_lt : builderBalance m a (builderIndexVal m a) - w < 2 ^ 64 := by omega
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hlt_u64), hbalNat, hwNat,
        UInt64.toNat_ofNat_of_lt' hdiff_lt]
    · have hnlt_u64 : ¬(UInt64.ofNat w < UInt64.ofNat (builderBalance m a (builderIndexVal m a))) := by
        rw [UInt64.lt_iff_toNat_lt, hwNat, hbalNat]; exact hlt_w
      simp only [hnlt_u64, hlt_w, ↓reduceIte]
      rfl
  rw [expectedBalance_eq_ethlib_of_lt hlt]
  unfold EthLib.Consensus.getBuilderBalanceAfterWithdrawals
  dsimp only
  rw [expectedWithdrawn_foldlM_eq, hw]
  simp only [Except.mapError, Except.map, bind, Except.bind, getBuilder_stateAt_some hlt,
    pure, Except.pure, hsat]

/-- Caller must:
- `state` is an 8-byte aligned, non-wrapping `BeaconState` (`gloas`) buffer covering its
  fixed fields through `builders` (`Fits state (beaconStateMinBytes a.preset)`), with an
  8-byte aligned, non-wrapping `builders` part (`buildersPartOffset m a % 8 = 0`,
  `beaconStateMinBytes a.preset ≤ buildersPartOffset m a`,
  `Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a)`).
- `builderIndex` is an 8-byte aligned, non-wrapping 8-byte `u64` buffer (`Fits builderIndex 8`).
- `withdrawals` is an 8-byte aligned, non-wrapping `Withdrawals` value
  (`Fits a.withdrawals (withdrawalsBytes m a.withdrawals)`).
- `out` is an 8-byte aligned, non-wrapping 8-byte `u64` output buffer (`Fits out 8`),
  byte-disjoint from `state`'s fixed prefix, `state.builders` array, `builderIndex`, and
  `withdrawals`. -/
def entry (m : Memory) (a : Args) : Prop :=
  a.state % 8 = 0 ∧ Fits a.state (beaconStateMinBytes a.preset) ∧
  buildersPartOffset m a % 8 = 0 ∧ beaconStateMinBytes a.preset ≤ buildersPartOffset m a ∧
  Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) ∧
  a.builderIndex % 8 = 0 ∧ Fits a.builderIndex 8 ∧
  a.withdrawals % 8 = 0 ∧ Fits a.withdrawals (withdrawalsBytes m a.withdrawals) ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧
  Apart a.out 8 a.state (beaconStateMinBytes a.preset) ∧
  Apart a.out 8 (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) ∧
  Apart a.out 8 a.builderIndex 8 ∧
  Apart a.out 8 a.withdrawals (withdrawalsBytes m a.withdrawals)

/-- Declared readable footprint: `state` fixed prefix, `state.builders` array,
`builder_index`, and `withdrawals`. -/
def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state (beaconStateMinBytes a.preset) p ∨
  Within (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) p ∨
  Within a.builderIndex 8 p ∨
  Within a.withdrawals (withdrawalsBytes m a.withdrawals) p

/-- Declared writable footprint: the 8-byte `out` buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

/-- Reference behaviour matching
`EthLib.Consensus.getBuilderBalanceAfterWithdrawals`
with upfront `getBuilder` index validation:
- If `builder_index ≥ state.builders.count`: returns `LANTERN_INVALID_VALIDATOR_INDEX` (`31`)
  without modifying `out`.
- If `builder_index < state.builders.count` and withdrawal sum overflows `u64`: returns
  `LANTERN_INVALID_OVERFLOW` (`4`) without modifying `out`.
- Otherwise: returns `LANTERN_OK` (`0`) and writes
  `saturatingSub state.builders[builder_index].balance withdrawn` as an 8-byte little-endian
  `u64` to `out`. -/
def resultOf (res : Except EthLib.Consensus.AccessorError EthLib.Consensus.Gwei)
    (status : Nat) (m m' : Memory) (out : Nat) : Prop :=
  (∀ outVal, res = .ok outVal → status = Status.OK ∧ HoldsU64 m' out outVal.toNat) ∧
  (∀ aerr, res = .error (.arith aerr) →
    aerr = .overflow ∧ status = Status.INVALID_OVERFLOW ∧ SameBytes m m' out 8) ∧
  (∀ idx, res = .error (.builderIndexOutOfRange idx) →
    status = Status.INVALID_VALIDATOR_INDEX ∧ SameBytes m m' out 8) ∧
  (∀ e, (∀ aerr, e ≠ .arith aerr) → (∀ idx, e ≠ .builderIndexOutOfRange idx) →
    res ≠ .error e)

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  resultOf (expectedBalance m a) status m m' a.out

theorem result_invalid_idx {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hge : buildersCount m a ≤ builderIndexVal m a) :
    result m a status m' ↔ status = Status.INVALID_VALIDATOR_INDEX ∧ SameBytes m m' a.out 8 := by
  unfold result resultOf
  rw [expectedBalance_eq_invalid_idx hge]
  constructor
  · intro ⟨_, _, h3, _⟩
    exact h3 (UInt64.ofNat (builderIndexVal m a)) rfl
  · intro h
    refine ⟨fun _ h1 => (by cases h1), ?_⟩
    refine ⟨fun _ h2 => (by cases h2), ?_⟩
    refine ⟨fun _ h3 => ?_, ?_⟩
    · cases h3; exact h
    intro e _ hne heq
    cases heq
    exact hne (UInt64.ofNat (builderIndexVal m a)) rfl

theorem result_overflow {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hlt : builderIndexVal m a < buildersCount m a)
    (hov : expectedWithdrawn m a = .error .overflow) :
    result m a status m' ↔ status = Status.INVALID_OVERFLOW ∧ SameBytes m m' a.out 8 := by
  unfold result resultOf
  rw [expectedBalance_eq_overflow hlt hov]
  constructor
  · intro ⟨_, h2, _, _⟩
    exact ⟨(h2 .overflow rfl).2.1, (h2 .overflow rfl).2.2⟩
  · intro h
    refine ⟨fun _ h1 => (by cases h1), ?_⟩
    refine ⟨fun _ h2 => ?_, ?_⟩
    · cases h2; exact ⟨rfl, h⟩
    refine ⟨fun _ h3 => (by cases h3), ?_⟩
    intro e hne _ heq
    cases heq
    exact hne .overflow rfl

theorem result_ok {m : Memory} {a : Args} {status : Nat} {m' : Memory} {w : Nat}
    (hlt : builderIndexVal m a < buildersCount m a)
    (hw : expectedWithdrawn m a = .ok w) :
    result m a status m' ↔
      status = Status.OK ∧
      HoldsU64 m' a.out (saturatingSubNat (builderBalance m a (builderIndexVal m a)) w) := by
  have hbal_lt : builderBalance m a (builderIndexVal m a) < 2 ^ 64 := u64At_lt m _
  have hsat_lt : saturatingSubNat (builderBalance m a (builderIndexVal m a)) w < 2 ^ 64 := by
    unfold saturatingSubNat
    split <;> omega
  unfold result resultOf
  rw [expectedBalance_eq_ok hlt hw]
  constructor
  · intro ⟨h1, _, _, _⟩
    have h := h1 (UInt64.ofNat (saturatingSubNat (builderBalance m a (builderIndexVal m a)) w)) rfl
    rwa [UInt64.toNat_ofNat_of_lt' hsat_lt] at h
  · intro h
    refine ⟨fun v hv => ?_, ?_⟩
    · cases hv; rwa [UInt64.toNat_ofNat_of_lt' hsat_lt]
    refine ⟨fun _ h2 => (by cases h2), ?_⟩
    refine ⟨fun _ h3 => (by cases h3), ?_⟩
    intro _ _ _ heq; cases heq

/-- Function contract for `lantern_get_builder_balance_after_withdrawals`
(`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_get_builder_balance_after_withdrawals"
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

theorem spec_result_invalid_idx {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hge : buildersCount m a ≤ builderIndexVal m a) :
    spec.result m a status m' ↔ status = Status.INVALID_VALIDATOR_INDEX ∧ SameBytes m m' a.out 8 := by
  dsimp only [spec]
  exact result_invalid_idx hge

theorem spec_result_overflow {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hlt : builderIndexVal m a < buildersCount m a)
    (hov : expectedWithdrawn m a = .error .overflow) :
    spec.result m a status m' ↔ status = Status.INVALID_OVERFLOW ∧ SameBytes m m' a.out 8 := by
  dsimp only [spec]
  exact result_overflow hlt hov

theorem spec_result_ok {m : Memory} {a : Args} {status : Nat} {m' : Memory} {w : Nat}
    (hlt : builderIndexVal m a < buildersCount m a)
    (hw : expectedWithdrawn m a = .ok w) :
    spec.result m a status m' ↔
      status = Status.OK ∧
      HoldsU64 m' a.out (saturatingSubNat (builderBalance m a (builderIndexVal m a)) w) := by
  dsimp only [spec]
  exact result_ok hlt hw

private theorem except_cases_aux (P : Prop) (res : Except EthLib.Base.ArithError Nat)
    (h_err : ∀ e, res = .error e → P) (h_ok : ∀ w, res = .ok w → P) : P := by
  cases res with
  | error e => exact h_err e rfl
  | ok w => exact h_ok w rfl

theorem spec_result_of_cases {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (h_inv : buildersCount m a ≤ builderIndexVal m a →
      status = Status.INVALID_VALIDATOR_INDEX ∧ SameBytes m m' a.out 8)
    (h_err : builderIndexVal m a < buildersCount m a →
      expectedWithdrawn m a = .error .overflow →
      status = Status.INVALID_OVERFLOW ∧ SameBytes m m' a.out 8)
    (h_ok : ∀ w, builderIndexVal m a < buildersCount m a →
      expectedWithdrawn m a = .ok w →
      status = Status.OK ∧
      HoldsU64 m' a.out (saturatingSubNat (builderBalance m a (builderIndexVal m a)) w)) :
    spec.result m a status m' := by
  by_cases hlt : builderIndexVal m a < buildersCount m a
  · exact except_cases_aux (spec.result m a status m') (expectedWithdrawn m a)
      (fun e herr => by
        obtain rfl := withdrawnSumLoop_error_eq herr
        exact (spec_result_overflow (status := status) (m' := m') hlt herr).mpr
          (h_err hlt herr))
      (fun w hw =>
        (spec_result_ok (status := status) (m' := m') hlt hw).mpr (h_ok w hlt hw))
  · exact (spec_result_invalid_idx (status := status) (m' := m')
      (Nat.le_of_not_lt hlt)).mpr (h_inv (Nat.le_of_not_lt hlt))

private theorem result_match_ne_tooSmall
    (res : Except EthLib.Consensus.AccessorError EthLib.Consensus.Gwei)
    (s : Nat) (m m' : Memory) (out : Nat) :
    resultOf res s m m' out →
    s ≠ Status.BUFFER_TOO_SMALL := by
  unfold resultOf
  cases res with
  | ok v => intro h; rw [(h.1 v rfl).1]; decide
  | error e =>
    cases e with
    | arith aerr => intro h; rw [(h.2.1 aerr rfl).2.1]; decide
    | builderIndexOutOfRange idx => intro h; rw [(h.2.2.1 idx rfl).1]; decide
    | _ =>
      intro h
      exact absurd rfl (h.2.2.2 _ (fun _ hc => by cases hc) (fun _ hc => by cases hc))

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _
  dsimp only [spec, result]
  exact result_match_ne_tooSmall (expectedBalance m a) s m m' a.out

end Lantern.Reference.GetBuilderBalanceAfterWithdrawals
