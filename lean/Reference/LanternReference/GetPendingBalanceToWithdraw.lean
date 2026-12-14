import EthLib.Consensus.Accessors
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_get_pending_balance_to_withdraw` (`docs/reference/block-processing.md`,
`EthLib.Consensus.getPendingBalanceToWithdraw`).

Role: L1. Leaf function (`electra..gloas` × `mainnet`/`minimal`).
Arguments: `(state, validator_index, out)` where `state` points to a `BeaconState` buffer,
`validator_index` points to an 8-byte `u64`, and `out` points to an 8-byte `u64`.
Returns `Status.OK` (`0`) and writes the sum of `withdrawal.amount` for matching entries
to `out` when the sum fits in `u64`; returns `Status.INVALID_OVERFLOW` (`4`) leaving
`out` unchanged when the sum is `≥ 2^64`.
-/
namespace Lantern.Reference.GetPendingBalanceToWithdraw

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- ABI, preset, and fork arguments of
`lantern_get_pending_balance_to_withdraw(state, validator_index, out)`. -/
structure Args where
  preset : Preset
  fork : Fork
  state : Nat
  validatorIndex : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Pointer arguments in core ABI order (`state`, `validator_index`, `out`). -/
def argsList (a : Args) : List Nat := [a.state, a.validatorIndex, a.out]

/-- Map `Lantern.Models.Preset` to `EthLib.Consensus.Preset`. -/
def toEthLibPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => EthLib.Consensus.Preset.mainnet
  | .minimal => EthLib.Consensus.Preset.minimal

/-- Supported forks for `lantern_get_pending_balance_to_withdraw` (`electra..gloas`). -/
def isSupportedFork : Fork → Bool
  | .electra | .fulu | .gloas => true
  | _ => false

/-- Byte offset of `BeaconState.pending_partial_withdrawals` `PartRef` (`include/types.inc`). -/
def pendingPartialWithdrawalsOffset (p : Preset) (fk : Fork) : Nat :=
  match p, fk with
  | .mainnet, .gloas => 0x29c2d8
  | .mainnet, _ => 0x29c2c8
  | .minimal, .gloas => 0x28d8
  | .minimal, _ => 0x28c8

/-- Byte offset of `BeaconState.pending_partial_withdrawals.count` (`include/types.inc`). -/
def pendingPartialWithdrawalsCountOffset (p : Preset) (fk : Fork) : Nat :=
  pendingPartialWithdrawalsOffset p fk + 8

/-- Minimum fixed-part byte span of `BeaconState` covering `pending_partial_withdrawals`. -/
def beaconStateMinBytes (p : Preset) (fk : Fork) : Nat :=
  pendingPartialWithdrawalsCountOffset p fk + 8

/-- Size in bytes of one `PendingPartialWithdrawal` record (`PendingPartialWithdrawal__mem`). -/
def withdrawalMemBytes : Nat := 24

/-- Byte offset of `PendingPartialWithdrawal.validator_index` within a record. -/
def withdrawalValidatorIndexOffset : Nat := 0

/-- Byte offset of `PendingPartialWithdrawal.amount` within a record. -/
def withdrawalAmountOffset : Nat := 8

/-- Read `*validator_index` from memory. -/
def validatorIndexVal (m : Memory) (a : Args) : Nat :=
  u64At m a.validatorIndex

/-- Byte offset of the `pending_partial_withdrawals` part within `BeaconState`. -/
def partOffset (m : Memory) (a : Args) : Nat :=
  u64At m (a.state + pendingPartialWithdrawalsOffset a.preset a.fork)

/-- Number of entries in `state.pending_partial_withdrawals` (`PartRef.count`). -/
def partCount (m : Memory) (a : Args) : Nat :=
  u64At m (a.state + pendingPartialWithdrawalsCountOffset a.preset a.fork)

/-- Address of `state.pending_partial_withdrawals[i]` in memory. -/
def withdrawalAddr (m : Memory) (a : Args) (i : Nat) : Nat :=
  a.state + partOffset m a + withdrawalMemBytes * i

/-- Read `state.pending_partial_withdrawals[i].validator_index` from memory. -/
def entryValidatorIndex (m : Memory) (a : Args) (i : Nat) : Nat :=
  u64At m (withdrawalAddr m a i + withdrawalValidatorIndexOffset)

/-- Read `state.pending_partial_withdrawals[i].amount` from memory. -/
def entryAmount (m : Memory) (a : Args) (i : Nat) : Nat :=
  u64At m (withdrawalAddr m a i + withdrawalAmountOffset)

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

/-- Construct an `EthLib.Consensus.PendingPartialWithdrawal` from memory at entry `i`. -/
private def pendingWithdrawalAt (p : Preset) (fk : Fork) (m : Memory) (a : Nat) (i : Nat) :
    EthLib.Consensus.PendingPartialWithdrawal where
  validatorIndex := UInt64.ofNat
    (u64At m (a + u64At m (a + pendingPartialWithdrawalsOffset p fk) +
      withdrawalMemBytes * i + withdrawalValidatorIndexOffset))
  amount := UInt64.ofNat
    (u64At m (a + u64At m (a + pendingPartialWithdrawalsOffset p fk) +
      withdrawalMemBytes * i + withdrawalAmountOffset))
  withdrawableEpoch := 0

/-- Construct an `EthLib.Consensus.BeaconState (toEthLibPreset p) .glamsterdam` from
memory at `a`, carrying `pendingPartialWithdrawals`. -/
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
  pendingPartialWithdrawals := fun _ =>
    ⟨Array.ofFn fun i : Fin (u64At m (a + pendingPartialWithdrawalsCountOffset p fk)) =>
      pendingWithdrawalAt p fk m a i.val, by rfl⟩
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

/-- EthLib reference accessor: `EthLib.Consensus.getPendingBalanceToWithdraw`. -/
def ethLibPendingBalance (m : Memory) (a : Args) :
    Except EthLib.Consensus.AccessorError Nat :=
  (EthLib.Consensus.getPendingBalanceToWithdraw
    (stateAt a.preset a.fork m a.state) (by decide)
    (UInt64.ofNat (validatorIndexVal m a))).map UInt64.toNat

/-- Natural-number sum of matching withdrawal amounts over `[idx, idx + rem)`. -/
def suffixSum (m : Memory) (a : Args) : Nat → Nat → Nat
  | _, 0 => 0
  | idx, rem + 1 =>
    (if entryValidatorIndex m a idx = validatorIndexVal m a then entryAmount m a idx else 0) +
      suffixSum m a (idx + 1) rem

/-- Loop outcome with running accumulator `acc < 2^64` over `[idx, idx + rem)`:
returns `some sum` when no intermediate addition overflows `2^64`, or `none` on overflow. -/
def loopOutcome (m : Memory) (a : Args) : Nat → Nat → Nat → Option Nat
  | acc, _, 0 => some acc
  | acc, idx, rem + 1 =>
    if entryValidatorIndex m a idx = validatorIndexVal m a then
      let next := acc + entryAmount m a idx
      if next < 2 ^ 64 then loopOutcome m a next (idx + 1) rem else none
    else
      loopOutcome m a acc (idx + 1) rem

theorem loopOutcome_eq_of_lt (m : Memory) (a : Args) :
    ∀ (rem idx acc : Nat), acc < 2 ^ 64 →
      loopOutcome m a acc idx rem =
        if acc + suffixSum m a idx rem < 2 ^ 64
        then some (acc + suffixSum m a idx rem)
        else none
  | 0, idx, acc, hacc => by
    simp [loopOutcome, suffixSum, hacc]
  | rem + 1, idx, acc, hacc => by
    simp only [loopOutcome, suffixSum]
    by_cases hmatch : entryValidatorIndex m a idx = validatorIndexVal m a
    · simp only [hmatch, ↓reduceIte]
      by_cases hstep : acc + entryAmount m a idx < 2 ^ 64
      · have ih := loopOutcome_eq_of_lt m a rem (idx + 1) (acc + entryAmount m a idx) hstep
        simp only [hstep, ↓reduceIte, ih, Nat.add_assoc]
      · have hge : ¬(acc + (entryAmount m a idx + suffixSum m a (idx + 1) rem) < 2 ^ 64) := by
          omega
        simp only [hstep, ↓reduceIte, hge]
    · have ih := loopOutcome_eq_of_lt m a rem (idx + 1) acc hacc
      simp only [hmatch, ↓reduceIte, Nat.zero_add, ih]

private theorem uint64_ofNat_eq_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    UInt64.ofNat x = UInt64.ofNat y ↔ x = y := by
  constructor
  · intro h
    have ht : (UInt64.ofNat x).toNat = (UInt64.ofNat y).toNat := congrArg UInt64.toNat h
    rwa [UInt64.toNat_ofNat_of_lt' hx, UInt64.toNat_ofNat_of_lt' hy] at ht
  · intro h; rw [h]

private def entryTerm (m : Memory) (a : Args) (i : Nat) : Nat :=
  if (pendingWithdrawalAt a.preset a.fork m a.state i).validatorIndex =
      UInt64.ofNat (validatorIndexVal m a)
  then (pendingWithdrawalAt a.preset a.fork m a.state i).amount.toNat
  else 0

private theorem entryTerm_eq (m : Memory) (a : Args) (i : Nat) :
    entryTerm m a i =
      if entryValidatorIndex m a i = validatorIndexVal m a then entryAmount m a i else 0 := by
  have hv1 : (pendingWithdrawalAt a.preset a.fork m a.state i).validatorIndex =
      UInt64.ofNat (entryValidatorIndex m a i) := rfl
  have hamt : (pendingWithdrawalAt a.preset a.fork m a.state i).amount.toNat =
      entryAmount m a i := by
    have hlt : entryAmount m a i < 2 ^ 64 := u64At_lt m _
    exact UInt64.toNat_ofNat_of_lt' hlt
  have heq : (UInt64.ofNat (entryValidatorIndex m a i) =
      UInt64.ofNat (validatorIndexVal m a)) ↔
      entryValidatorIndex m a i = validatorIndexVal m a :=
    uint64_ofNat_eq_iff (u64At_lt m _) (u64At_lt m _)
  dsimp only [entryTerm]
  rw [hv1, hamt]
  by_cases hm : entryValidatorIndex m a i = validatorIndexVal m a
  · have hmu : UInt64.ofNat (entryValidatorIndex m a i) = UInt64.ofNat (validatorIndexVal m a) :=
      heq.mpr hm
    simp [hm]
  · have hmu : UInt64.ofNat (entryValidatorIndex m a i) ≠ UInt64.ofNat (validatorIndexVal m a) :=
      fun h => hm (heq.mp h)
    simp [hm, hmu]

private theorem list_ofFn_sum_eq_suffixSum (m : Memory) (a : Args) :
    ∀ (rem idx : Nat),
      (List.ofFn fun i : Fin rem => entryTerm m a (idx + i.val)).sum = suffixSum m a idx rem
  | 0, idx => by simp [suffixSum]
  | rem + 1, idx => by
    rw [List.ofFn_succ, List.sum_cons]
    have ih := list_ofFn_sum_eq_suffixSum m a rem (idx + 1)
    have hshift : (fun i : Fin rem => entryTerm m a (idx + i.succ.val)) =
        (fun i : Fin rem => entryTerm m a (idx + 1 + i.val)) := by
      funext i
      have hadd : idx + i.succ.val = idx + 1 + i.val := by simp [Fin.val_succ]; omega
      rw [hadd]
    simp only [Fin.val_zero, Nat.add_zero, entryTerm_eq m a idx]
    rw [hshift, ih]
    rfl

private theorem stateAt_pending_data (p : Preset) (fk : Fork) (m : Memory) (a : Nat) :
    ((stateAt p fk m a).pendingPartialWithdrawals (by decide)).data =
      Array.ofFn fun i : Fin (u64At m (a + pendingPartialWithdrawalsCountOffset p fk)) =>
        pendingWithdrawalAt p fk m a i.val := rfl

theorem ethLibTotal_eq_suffixSum (m : Memory) (a : Args) :
    (((stateAt a.preset a.fork m a.state).pendingPartialWithdrawals (by decide)).data.toList.map
      fun withdrawal =>
        if withdrawal.validatorIndex = UInt64.ofNat (validatorIndexVal m a)
        then withdrawal.amount.toNat else 0).sum =
      suffixSum m a 0 (partCount m a) := by
  rw [stateAt_pending_data, Array.toList_ofFn, List.map_ofFn]
  have h0 : (fun i : Fin (partCount m a) =>
      (fun withdrawal : EthLib.Consensus.PendingPartialWithdrawal =>
        if withdrawal.validatorIndex = UInt64.ofNat (validatorIndexVal m a)
        then withdrawal.amount.toNat else 0)
        (pendingWithdrawalAt a.preset a.fork m a.state i.val)) =
      (fun i : Fin (partCount m a) => entryTerm m a (0 + i.val)) := by
    funext i
    dsimp only [entryTerm]
    rw [Nat.zero_add]
  change (List.ofFn ((fun withdrawal : EthLib.Consensus.PendingPartialWithdrawal =>
      if withdrawal.validatorIndex = UInt64.ofNat (validatorIndexVal m a)
      then withdrawal.amount.toNat else 0) ∘
      fun i : Fin (partCount m a) => pendingWithdrawalAt a.preset a.fork m a.state i.val)).sum = _
  dsimp only [Function.comp_def]
  rw [h0]
  exact list_ofFn_sum_eq_suffixSum m a (partCount m a) 0

theorem ethLibPendingBalance_eq (m : Memory) (a : Args) :
    ethLibPendingBalance m a =
      match loopOutcome m a 0 0 (partCount m a) with
      | some total => .ok total
      | none => .error (.balanceOverflow (suffixSum m a 0 (partCount m a))) := by
  have hloop := loopOutcome_eq_of_lt m a (partCount m a) 0 0 (by decide)
  simp only [Nat.zero_add] at hloop
  unfold ethLibPendingBalance EthLib.Consensus.getPendingBalanceToWithdraw
  rw [ethLibTotal_eq_suffixSum m a, hloop]
  unfold EthLib.Base.Uint64.ofNat?
  by_cases hlt : suffixSum m a 0 (partCount m a) < 2 ^ 64
  · simp [hlt, Except.map]
  · simp [hlt, Except.map]

/-- Caller must:
- `a.fork` is in `electra..gloas`.
- `state` is an 8-byte aligned, non-wrapping `BeaconState` buffer covering its fixed part
  (`Fits a.state (beaconStateMinBytes a.preset a.fork)`).
- `state.pending_partial_withdrawals` `PartRef` points to an 8-byte aligned, non-wrapping
  `PendingPartialWithdrawal` array after the fixed part
  (`beaconStateMinBytes a.preset a.fork ≤ partOffset m a` and
  `Fits (a.state + partOffset m a) (withdrawalMemBytes * partCount m a)`).
- `validator_index` is an 8-byte aligned, non-wrapping `u64` buffer.
- `out` is an 8-byte aligned, non-wrapping `u64` output buffer, byte-disjoint from
  `state` fixed prefix, `state.pending_partial_withdrawals`, and `validator_index`. -/
def entry (m : Memory) (a : Args) : Prop :=
  isSupportedFork a.fork = true ∧
  a.state % 8 = 0 ∧ Fits a.state (beaconStateMinBytes a.preset a.fork) ∧
  partOffset m a % 8 = 0 ∧ beaconStateMinBytes a.preset a.fork ≤ partOffset m a ∧
  Fits (a.state + partOffset m a) (withdrawalMemBytes * partCount m a) ∧
  a.validatorIndex % 8 = 0 ∧ Fits a.validatorIndex 8 ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧
  Apart a.out 8 a.state (beaconStateMinBytes a.preset a.fork) ∧
  Apart a.out 8 (a.state + partOffset m a) (withdrawalMemBytes * partCount m a) ∧
  Apart a.out 8 a.validatorIndex 8

/-- Declared readable footprint: `state` fixed prefix, `state.pending_partial_withdrawals`
array, and `validator_index`. -/
def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state (beaconStateMinBytes a.preset a.fork) p ∨
  Within (a.state + partOffset m a) (withdrawalMemBytes * partCount m a) p ∨
  Within a.validatorIndex 8 p

/-- Declared writable footprint: the 8-byte `out` buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

/-- Reference behaviour backed by `EthLib.Consensus.getPendingBalanceToWithdraw`:
returns `LANTERN_OK` (`0`) and writes the sum to `out` when `< 2^64`, or returns
`LANTERN_INVALID_OVERFLOW` (`4`) leaving `out` unchanged when `≥ 2^64`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  (∃ total, ethLibPendingBalance m a = .ok total ∧
    status = Status.OK ∧ HoldsU64 m' a.out total) ∨
  (∃ total, ethLibPendingBalance m a = .error (.balanceOverflow total) ∧
    status = Status.INVALID_OVERFLOW ∧ SameBytes m m' a.out 8)

theorem result_eq_loopOutcome (m : Memory) (a : Args) (status : Nat) (m' : Memory) :
    result m a status m' ↔
      match loopOutcome m a 0 0 (partCount m a) with
      | some total => status = Status.OK ∧ HoldsU64 m' a.out total
      | none => status = Status.INVALID_OVERFLOW ∧ SameBytes m m' a.out 8 := by
  unfold result
  rw [ethLibPendingBalance_eq m a]
  cases loopOutcome m a 0 0 (partCount m a) with
  | some total => simp
  | none => simp

/-- Function contract for `lantern_get_pending_balance_to_withdraw` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_get_pending_balance_to_withdraw"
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

end Lantern.Reference.GetPendingBalanceToWithdraw
