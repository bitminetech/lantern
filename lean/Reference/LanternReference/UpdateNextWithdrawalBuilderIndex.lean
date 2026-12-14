import EthLib.Consensus.Transition.Withdrawals
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_update_next_withdrawal_builder_index` (`docs/reference/block-processing.md`,
`EthLib.Consensus.updateNextWithdrawalBuilderIndex`).

Role: L1. Leaf function (`<fork>.o`, gloas × 2 presets).
Arguments: `(state, processed_builders_sweep_count)` where `state` points to a
`BeaconState` buffer (`gloas`) and `processed_builders_sweep_count` points to an 8-byte `u64`.
Returns `LANTERN_OK` (`0`) on success (leaving `state` unchanged when `state.builders.count = 0`),
or `LANTERN_INVALID_OVERFLOW` (`4`) without modifying `state` when
`state.builders.count > 0` and `state.next_withdrawal_builder_index + *processed_builders_sweep_count ≥ 2^64`.
-/
namespace Lantern.Reference.UpdateNextWithdrawalBuilderIndex

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- ABI and preset arguments of
`lantern_update_next_withdrawal_builder_index(state, processed_builders_sweep_count)`. -/
structure Args where
  preset : Preset
  state : Nat
  processed_builders_sweep_count : Nat
  deriving DecidableEq, Repr

/-- Pointer arguments in core ABI order (`state`, `processed_builders_sweep_count`). -/
def argsList (a : Args) : List Nat := [a.state, a.processed_builders_sweep_count]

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

/-- Byte offset of `BeaconState.next_withdrawal_builder_index` (`gloas`, `include/types.inc`). -/
def nextWithdrawalBuilderIndexOffset : Preset → Nat
  | .mainnet => 0x29c508
  | .minimal => 0x2988

/-- Minimum fixed-part byte span of `BeaconState` covering `builders` and
`next_withdrawal_builder_index`. -/
def beaconStateMinBytes (p : Preset) : Nat :=
  nextWithdrawalBuilderIndexOffset p + 8

/-- Read `state.builders.count` from memory. -/
def buildersCount (m : Memory) (a : Args) : Nat :=
  u64At m (a.state + buildersCountOffset a.preset)

/-- Read `state.next_withdrawal_builder_index` from memory. -/
def nextBuilderIndex (m : Memory) (a : Args) : Nat :=
  u64At m (a.state + nextWithdrawalBuilderIndexOffset a.preset)

/-- Read `*processed_builders_sweep_count` from memory. -/
def sweepCount (m : Memory) (a : Args) : Nat :=
  u64At m a.processed_builders_sweep_count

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

/-- Dummy `EthLib.Consensus.Builder` used solely to populate `builders.data.size`. -/
private def dummyBuilder : EthLib.Consensus.Builder where
  pubkey := ⟨Vector.replicate 48 0⟩
  version := 0
  executionAddress := Vector.replicate 20 0
  balance := 0
  depositEpoch := 0
  withdrawableEpoch := 0

/-- Construct an `EthLib.Consensus.BeaconState (toEthLibPreset p) .glamsterdam` from
memory at `a`, carrying `builders` count and `nextWithdrawalBuilderIndex`. -/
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
  builders := fun _ => ⟨Array.replicate (u64At m (a + buildersCountOffset p)) dummyBuilder⟩
  nextWithdrawalBuilderIndex := fun _ =>
    UInt64.ofNat (u64At m (a + nextWithdrawalBuilderIndexOffset p))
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

private theorem stateAt_builders_size (p : Preset) (m : Memory) (a : Nat) :
    ((stateAt p m a).builders (by decide)).data.size = u64At m (a + buildersCountOffset p) := by
  simp [stateAt, Array.size_replicate]

private theorem stateAt_nextWithdrawalBuilderIndex (p : Preset) (m : Memory) (a : Nat) :
    (stateAt p m a).nextWithdrawalBuilderIndex (by decide) =
      UInt64.ofNat (u64At m (a + nextWithdrawalBuilderIndexOffset p)) := rfl

private theorem updateNextWithdrawalBuilderIndex_map_eq {p : Preset}
    (s : EthLib.Consensus.BeaconState (toEthLibPreset p) .glamsterdam) (count : UInt64) :
    ((EthLib.Consensus.updateNextWithdrawalBuilderIndex s (by decide) count).map
      fun s' => (s'.nextWithdrawalBuilderIndex (by decide)).toNat) =
    if (s.builders (by decide)).data.size = 0 then
      .ok (s.nextWithdrawalBuilderIndex (by decide)).toNat
    else
      (EthLib.Consensus.liftArith
        (EthLib.Base.Uint64.addChecked (s.nextWithdrawalBuilderIndex (by decide)) count)).map
        fun next => (next.toNat % (s.builders (by decide)).data.size).toUInt64.toNat := by
  unfold EthLib.Consensus.updateNextWithdrawalBuilderIndex
  dsimp only
  by_cases hsz : (s.builders (by decide)).data.size = 0
  · simp [hsz, pure, Except.pure, Except.map]
  · simp only [hsz, ↓reduceIte]
    cases h : EthLib.Consensus.liftArith
        (EthLib.Base.Uint64.addChecked (s.nextWithdrawalBuilderIndex (by decide)) count) with
    | error e => simp [Except.bind, bind, Except.map]
    | ok next => simp [Except.bind, bind, pure, Except.pure, Except.map]

/-- EthLib reference state transition: `EthLib.Consensus.updateNextWithdrawalBuilderIndex`. -/
def expectedTransition (m : Memory) (a : Args) :
    Except EthLib.Consensus.AccessorError
      (EthLib.Consensus.BeaconState (toEthLibPreset a.preset) .glamsterdam) :=
  EthLib.Consensus.updateNextWithdrawalBuilderIndex
    (stateAt a.preset m a.state) (by decide)
    (UInt64.ofNat (sweepCount m a))

/-- Expected `next_withdrawal_builder_index` (or overflow error) from EthLib. -/
def expectedNextWithdrawalBuilderIndex (m : Memory) (a : Args) :
    Except EthLib.Consensus.AccessorError Nat :=
  (expectedTransition m a).map fun s => (s.nextWithdrawalBuilderIndex (by decide)).toNat

theorem expectedNextWithdrawalBuilderIndex_zero {m : Memory} {a : Args}
    (hz : buildersCount m a = 0) :
    expectedNextWithdrawalBuilderIndex m a = .ok (nextBuilderIndex m a) := by
  have hsz : ((stateAt a.preset m a.state).builders (by decide)).data.size = 0 := by
    rw [stateAt_builders_size]; exact hz
  have hlt : nextBuilderIndex m a < 2 ^ 64 := u64At_lt m _
  unfold expectedNextWithdrawalBuilderIndex expectedTransition
  rw [updateNextWithdrawalBuilderIndex_map_eq, hsz]
  simp only [↓reduceIte, stateAt_nextWithdrawalBuilderIndex]
  change Except.ok (UInt64.ofNat (nextBuilderIndex m a)).toNat = Except.ok (nextBuilderIndex m a)
  rw [UInt64.toNat_ofNat_of_lt' hlt]

theorem expectedNextWithdrawalBuilderIndex_pos {m : Memory} {a : Args}
    (hpos : 0 < buildersCount m a)
    (hnoOv : nextBuilderIndex m a + sweepCount m a < 2 ^ 64) :
    expectedNextWithdrawalBuilderIndex m a =
      .ok ((nextBuilderIndex m a + sweepCount m a) % buildersCount m a) := by
  have hsz : ((stateAt a.preset m a.state).builders (by decide)).data.size = buildersCount m a :=
    stateAt_builders_size a.preset m a.state
  have hne0 : buildersCount m a ≠ 0 := Nat.ne_of_gt hpos
  have hidx_lt : nextBuilderIndex m a < 2 ^ 64 := u64At_lt m _
  have hcnt_lt : sweepCount m a < 2 ^ 64 := u64At_lt m _
  have hidxNat : (UInt64.ofNat (nextBuilderIndex m a)).toNat = nextBuilderIndex m a :=
    UInt64.toNat_ofNat_of_lt' hidx_lt
  have hcntNat : (UInt64.ofNat (sweepCount m a)).toNat = sweepCount m a :=
    UInt64.toNat_ofNat_of_lt' hcnt_lt
  have hsum_lt : (UInt64.ofNat (nextBuilderIndex m a)).toNat +
      (UInt64.ofNat (sweepCount m a)).toNat < 2 ^ 64 := by
    rw [hidxNat, hcntNat]; exact hnoOv
  have hadd : EthLib.Base.Uint64.addChecked
      (UInt64.ofNat (nextBuilderIndex m a)) (UInt64.ofNat (sweepCount m a)) =
      .ok (UInt64.ofNat (nextBuilderIndex m a) + UInt64.ofNat (sweepCount m a)) := by
    unfold EthLib.Base.Uint64.addChecked
    simp only [hsum_lt, ↓reduceIte]
  have hmod_lt : (nextBuilderIndex m a + sweepCount m a) % buildersCount m a < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ hpos) (Nat.le_of_lt (u64At_lt m _))
  unfold expectedNextWithdrawalBuilderIndex expectedTransition
  rw [updateNextWithdrawalBuilderIndex_map_eq, hsz]
  simp only [hne0, ↓reduceIte, stateAt_nextWithdrawalBuilderIndex]
  change (EthLib.Consensus.liftArith
      (EthLib.Base.Uint64.addChecked
        (UInt64.ofNat (nextBuilderIndex m a)) (UInt64.ofNat (sweepCount m a)))).map
      (fun next => (next.toNat % buildersCount m a).toUInt64.toNat) = _
  unfold EthLib.Consensus.liftArith
  rw [hadd]
  simp only [Except.mapError, Except.map]
  rw [UInt64.toNat_add, hidxNat, hcntNat, Nat.mod_eq_of_lt hnoOv,
    UInt64.toNat_ofNat_of_lt' hmod_lt]

theorem expectedNextWithdrawalBuilderIndex_overflow {m : Memory} {a : Args}
    (hpos : 0 < buildersCount m a)
    (hov : 2 ^ 64 ≤ nextBuilderIndex m a + sweepCount m a) :
    expectedNextWithdrawalBuilderIndex m a = .error (.arith .overflow) := by
  have hsz : ((stateAt a.preset m a.state).builders (by decide)).data.size = buildersCount m a :=
    stateAt_builders_size a.preset m a.state
  have hne0 : buildersCount m a ≠ 0 := Nat.ne_of_gt hpos
  have hidx_lt : nextBuilderIndex m a < 2 ^ 64 := u64At_lt m _
  have hcnt_lt : sweepCount m a < 2 ^ 64 := u64At_lt m _
  have hidxNat : (UInt64.ofNat (nextBuilderIndex m a)).toNat = nextBuilderIndex m a :=
    UInt64.toNat_ofNat_of_lt' hidx_lt
  have hcntNat : (UInt64.ofNat (sweepCount m a)).toNat = sweepCount m a :=
    UInt64.toNat_ofNat_of_lt' hcnt_lt
  have hsum_ge : ¬((UInt64.ofNat (nextBuilderIndex m a)).toNat +
      (UInt64.ofNat (sweepCount m a)).toNat < 2 ^ 64) := by
    rw [hidxNat, hcntNat]; omega
  have hadd : EthLib.Base.Uint64.addChecked
      (UInt64.ofNat (nextBuilderIndex m a)) (UInt64.ofNat (sweepCount m a)) =
      .error .overflow := by
    unfold EthLib.Base.Uint64.addChecked
    simp only [hsum_ge, ↓reduceIte]
  unfold expectedNextWithdrawalBuilderIndex expectedTransition
  rw [updateNextWithdrawalBuilderIndex_map_eq, hsz]
  simp only [hne0, ↓reduceIte, stateAt_nextWithdrawalBuilderIndex]
  change (EthLib.Consensus.liftArith
      (EthLib.Base.Uint64.addChecked
        (UInt64.ofNat (nextBuilderIndex m a)) (UInt64.ofNat (sweepCount m a)))).map
      (fun next => (next.toNat % buildersCount m a).toUInt64.toNat) = _
  unfold EthLib.Consensus.liftArith
  rw [hadd]
  rfl

/-- Caller must:
- `state` is an 8-byte aligned, non-wrapping `BeaconState` (`gloas`) buffer covering its
  fixed fields through `next_withdrawal_builder_index + 8` (`Fits state (beaconStateMinBytes a.preset)`).
- `processed_builders_sweep_count` is an 8-byte aligned, non-wrapping `u64` pointer
  (`Fits processed_builders_sweep_count 8`).
- `state` and `processed_builders_sweep_count` are byte-disjoint
  (`Apart state (beaconStateMinBytes a.preset) processed_builders_sweep_count 8`). -/
def entry (_m : Memory) (a : Args) : Prop :=
  a.state % 8 = 0 ∧ Fits a.state (beaconStateMinBytes a.preset) ∧
  a.processed_builders_sweep_count % 8 = 0 ∧ Fits a.processed_builders_sweep_count 8 ∧
  Apart a.state (beaconStateMinBytes a.preset) a.processed_builders_sweep_count 8

/-- Declared readable footprint: the `state` fixed prefix and `processed_builders_sweep_count`. -/
def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state (beaconStateMinBytes a.preset) p ∨
  Within a.processed_builders_sweep_count 8 p

/-- Declared writable (and portable `state`) footprint: the `state` fixed prefix. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state (beaconStateMinBytes a.preset) p

/-- Reference behaviour: matches `EthLib.Consensus.updateNextWithdrawalBuilderIndex`:
- If `state.builders.count = 0`: returns `LANTERN_OK` (`0`) and leaves `state` unchanged.
- If `state.builders.count > 0` and sum `< 2^64`: returns `LANTERN_OK` (`0`), updates
  `state.next_withdrawal_builder_index` to `(next + count) % builders.count`, and preserves
  all other bytes in `state`.
- If `state.builders.count > 0` and sum `≥ 2^64`: returns `LANTERN_INVALID_OVERFLOW` (`4`)
  and leaves `state` byte-for-byte unchanged. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  let off := nextWithdrawalBuilderIndexOffset a.preset
  match expectedNextWithdrawalBuilderIndex m a with
  | .ok newIdx =>
    status = Status.OK ∧
    HoldsU64 m' (a.state + off) newIdx ∧
    (∀ i, i < beaconStateMinBytes a.preset →
      ¬(off ≤ i ∧ i < off + 8) → m' (addr (a.state + i)) = m (addr (a.state + i)))
  | .error _ =>
    status = Status.INVALID_OVERFLOW ∧
    (∀ i, i < beaconStateMinBytes a.preset → m' (addr (a.state + i)) = m (addr (a.state + i)))

/-- Function contract for `lantern_update_next_withdrawal_builder_index`
(`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_update_next_withdrawal_builder_index"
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
  intro m a s m' _ _
  dsimp only [spec, result]
  cases expectedNextWithdrawalBuilderIndex m a with
  | ok newIdx => intro h; rw [h.1]; decide
  | error e => intro h; rw [h.1]; decide

end Lantern.Reference.UpdateNextWithdrawalBuilderIndex
