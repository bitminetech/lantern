import EthLib.Consensus.Builders
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_is_active_builder` (`docs/reference/block-processing.md`,
`EthLib.Consensus.isActiveBuilder`).

Role: L1. Leaf function (`gloas` × `mainnet`/`minimal`).
Arguments: `(state, builder_index, out)` where `state` points to a `BeaconState` buffer
(`gloas`), `builder_index` points to an 8-byte `u64`, and `out` points to an 8-byte
`u64` (`1` or `0`). Returns `LANTERN_OK` (`0`) when `builder_index < state.builders.count`,
or `LANTERN_INVALID_VALIDATOR_INDEX` (`31`) without writing `out` otherwise.
-/
namespace Lantern.Reference.IsActiveBuilder

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- ABI and preset arguments of `lantern_is_active_builder(state, builder_index, out)`. -/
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

/-- Byte offset of `BeaconState.finalized_checkpoint.epoch` (`gloas`, `include/types.inc`). -/
def finalizedCheckpointEpochOffset : Preset → Nat
  | .mainnet => 0x2901c0
  | .minimal => 0x1bc0

/-- Byte offset of `BeaconState.builders` `PartRef` (`gloas`, `include/types.inc`). -/
def buildersOffset : Preset → Nat
  | .mainnet => 0x29c4f8
  | .minimal => 0x2978

/-- Byte offset of `BeaconState.builders.count` (`gloas`). -/
def buildersCountOffset (p : Preset) : Nat :=
  buildersOffset p + 8

/-- Minimum fixed-part byte span of `BeaconState` covering `finalized_checkpoint` and `builders`. -/
def beaconStateMinBytes (p : Preset) : Nat :=
  buildersCountOffset p + 8

/-- Size in bytes of one `Builder` record (`Builder__mem` in `include/types.inc`). -/
def builderMemBytes : Nat := 0x60

/-- Byte offset of `Builder.deposit_epoch` within `Builder`. -/
def builderDepositEpochOffset : Nat := 0x50

/-- Byte offset of `Builder.withdrawable_epoch` within `Builder`. -/
def builderWithdrawableEpochOffset : Nat := 0x58

/-- `FAR_FUTURE_EPOCH` (`2^64 - 1`, `include/lantern.inc`). -/
def farFutureEpoch : Nat := 2 ^ 64 - 1

/-- Read `*builder_index` from memory. -/
def builderIndexVal (m : Memory) (a : Args) : Nat :=
  u64At m a.builderIndex

/-- Read `state.finalized_checkpoint.epoch` from memory. -/
def finalizedCheckpointEpoch (m : Memory) (a : Args) : Nat :=
  u64At m (a.state + finalizedCheckpointEpochOffset a.preset)

/-- Byte offset of the `builders` part within the `BeaconState` buffer. -/
def buildersPartOffset (m : Memory) (a : Args) : Nat :=
  u64At m (a.state + buildersOffset a.preset)

/-- Number of builders in `state.builders` (`PartRef.count`). -/
def buildersCount (m : Memory) (a : Args) : Nat :=
  u64At m (a.state + buildersCountOffset a.preset)

/-- Address of `state.builders[i]` in memory. -/
def builderAddr (m : Memory) (a : Args) (i : Nat) : Nat :=
  a.state + buildersPartOffset m a + builderMemBytes * i

/-- Read `state.builders[i].deposit_epoch` from memory. -/
def builderDepositEpoch (m : Memory) (a : Args) (i : Nat) : Nat :=
  u64At m (builderAddr m a i + builderDepositEpochOffset)

/-- Read `state.builders[i].withdrawable_epoch` from memory. -/
def builderWithdrawableEpoch (m : Memory) (a : Args) (i : Nat) : Nat :=
  u64At m (builderAddr m a i + builderWithdrawableEpochOffset)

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
    depositEpoch := UInt64.ofNat
      (u64At m (a + u64At m (a + buildersOffset p) + builderMemBytes * i + builderDepositEpochOffset))
    withdrawableEpoch := UInt64.ofNat
      (u64At m (a + u64At m (a + buildersOffset p) + builderMemBytes * i + builderWithdrawableEpochOffset)) }

/-- Construct an `EthLib.Consensus.BeaconState (toEthLibPreset p) .glamsterdam` from
memory at `a`, carrying `finalizedCheckpoint` and `builders`. -/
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
  finalizedCheckpoint := ⟨UInt64.ofNat (u64At m (a + finalizedCheckpointEpochOffset p)), Vector.replicate 32 0⟩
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
  builders := fun _ => ⟨Array.ofFn fun i : Fin (u64At m (a + buildersCountOffset p)) =>
    builderAt p m a i.val⟩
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

/-- EthLib reference call: `EthLib.Consensus.isActiveBuilder`. -/
def ref (m : Memory) (a : Args) : Except EthLib.Consensus.AccessorError Bool :=
  EthLib.Consensus.isActiveBuilder (stateAt a.preset m a.state) (by decide)
    (UInt64.ofNat (builderIndexVal m a))

private theorem stateAt_finalizedCheckpoint_epoch (p : Preset) (m : Memory) (a : Nat) :
    (stateAt p m a).finalizedCheckpoint.epoch =
      UInt64.ofNat (u64At m (a + finalizedCheckpointEpochOffset p)) := rfl

private theorem stateAt_builders (p : Preset) (m : Memory) (a : Nat) :
    ((stateAt p m a).builders (by decide)).data =
      Array.ofFn fun i : Fin (u64At m (a + buildersCountOffset p)) => builderAt p m a i.val := rfl

private theorem uint64_beq_iff {x y : UInt64} : (x == y) = decide (x.toNat = y.toNat) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; rw [h]
  · intro h
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    exact h

theorem ref_eq_error {m : Memory} {a : Args} (hge : buildersCount m a ≤ builderIndexVal m a) :
    ref m a = .error (.builderIndexOutOfRange (UInt64.ofNat (builderIndexVal m a))) := by
  have hidx : (UInt64.ofNat (builderIndexVal m a)).toNat = builderIndexVal m a :=
    UInt64.toNat_ofNat_of_lt' (u64At_lt m _)
  have hsz : ((stateAt a.preset m a.state).builders (by decide)).data.size = buildersCount m a := by
    rw [stateAt_builders, Array.size_ofFn]; rfl
  have hnot : ¬((UInt64.ofNat (builderIndexVal m a)).toNat <
      ((stateAt a.preset m a.state).builders (by decide)).data.size) := by
    rw [hidx, hsz]; omega
  unfold ref EthLib.Consensus.isActiveBuilder EthLib.Consensus.getBuilder
  rw [Array.getElem?_eq_none (Nat.le_of_not_lt hnot)]
  rfl

theorem ref_eq_ok {m : Memory} {a : Args} (hlt : builderIndexVal m a < buildersCount m a) :
    ref m a = .ok (decide (builderDepositEpoch m a (builderIndexVal m a) < finalizedCheckpointEpoch m a ∧
      builderWithdrawableEpoch m a (builderIndexVal m a) = farFutureEpoch)) := by
  have hidx : (UInt64.ofNat (builderIndexVal m a)).toNat = builderIndexVal m a :=
    UInt64.toNat_ofNat_of_lt' (u64At_lt m _)
  have hsz : ((stateAt a.preset m a.state).builders (by decide)).data.size = buildersCount m a := by
    rw [stateAt_builders, Array.size_ofFn]; rfl
  have hlt' : (UInt64.ofNat (builderIndexVal m a)).toNat <
      ((stateAt a.preset m a.state).builders (by decide)).data.size := by
    rw [hidx, hsz]; exact hlt
  have hget : EthLib.Consensus.getBuilder (stateAt a.preset m a.state) (by decide)
      (UInt64.ofNat (builderIndexVal m a)) = .ok (builderAt a.preset m a.state (builderIndexVal m a)) := by
    unfold EthLib.Consensus.getBuilder
    rw [Array.getElem?_eq_getElem hlt']
    simp only [stateAt_builders, Array.getElem_ofFn, hidx]
  unfold ref EthLib.Consensus.isActiveBuilder
  rw [hget]
  dsimp only [bind, Except.bind, pure, Except.pure]
  apply congrArg Except.ok
  rw [stateAt_finalizedCheckpoint_epoch]
  have hdep : (builderAt a.preset m a.state (builderIndexVal m a)).depositEpoch.toNat =
      builderDepositEpoch m a (builderIndexVal m a) :=
    UInt64.toNat_ofNat_of_lt' (u64At_lt m _)
  have hwe : (builderAt a.preset m a.state (builderIndexVal m a)).withdrawableEpoch.toNat =
      builderWithdrawableEpoch m a (builderIndexVal m a) :=
    UInt64.toNat_ofNat_of_lt' (u64At_lt m _)
  have hfin : (UInt64.ofNat (u64At m (a.state + finalizedCheckpointEpochOffset a.preset))).toNat =
      finalizedCheckpointEpoch m a :=
    UInt64.toNat_ofNat_of_lt' (u64At_lt m _)
  have hfar : EthLib.Consensus.FAR_FUTURE_EPOCH.toNat = farFutureEpoch := by
    unfold EthLib.Consensus.FAR_FUTURE_EPOCH farFutureEpoch
    decide
  have h1 : ((builderAt a.preset m a.state (builderIndexVal m a)).depositEpoch <
      UInt64.ofNat (u64At m (a.state + finalizedCheckpointEpochOffset a.preset))) ↔
      builderDepositEpoch m a (builderIndexVal m a) < finalizedCheckpointEpoch m a := by
    change _ < _ ↔ _
    rw [UInt64.lt_iff_toNat_lt, hdep, hfin]
  rw [uint64_beq_iff, hwe, hfar]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, h1]

/-- Caller must:
- `state` is an 8-byte aligned, non-wrapping `BeaconState` (`gloas`) buffer covering its
  fixed fields through `builders` (`Fits state (beaconStateMinBytes a.preset)`).
- `state.builders` `PartRef` points to an 8-byte aligned, non-wrapping `Builder` array
  after the fixed prefix (`buildersPartOffset m a % 8 = 0`,
  `beaconStateMinBytes a.preset ≤ buildersPartOffset m a`, and
  `Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a)`).
- `builderIndex` is an 8-byte aligned, non-wrapping 8-byte `u64` buffer (`Fits builderIndex 8`).
- `out` is an 8-byte aligned, non-wrapping 8-byte `u64` output buffer (`Fits out 8`).
- `out` is byte-disjoint from `state`'s fixed prefix, `state.builders` array, and `builderIndex`. -/
def entry (m : Memory) (a : Args) : Prop :=
  a.state % 8 = 0 ∧ Fits a.state (beaconStateMinBytes a.preset) ∧
  buildersPartOffset m a % 8 = 0 ∧ beaconStateMinBytes a.preset ≤ buildersPartOffset m a ∧
  Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) ∧
  a.builderIndex % 8 = 0 ∧ Fits a.builderIndex 8 ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧
  Apart a.out 8 a.state (beaconStateMinBytes a.preset) ∧
  Apart a.out 8 (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) ∧
  Apart a.out 8 a.builderIndex 8

/-- Declared readable footprint: `state` fixed prefix, `state.builders` array, and `builderIndex`. -/
def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state (beaconStateMinBytes a.preset) p ∨
  Within (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) p ∨
  Within a.builderIndex 8 p

/-- Declared writable footprint: the 8-byte `out` buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

/-- Reference behaviour: matches `EthLib.Consensus.isActiveBuilder`:
- If `builder_index ≥ state.builders.count`: returns `LANTERN_INVALID_VALIDATOR_INDEX` (`31`)
  and does not write `out`.
- If `builder_index < state.builders.count`: returns `LANTERN_OK` (`0`) and writes `1` or `0`
  (as 8-byte little-endian `u64`) to `out`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  (∃ active, ref m a = .ok active ∧ status = Status.OK ∧
    HoldsU64 m' a.out (if active then 1 else 0)) ∨
  (∃ err, ref m a = .error err ∧ status = Status.INVALID_VALIDATOR_INDEX ∧
    SameBytes m m' a.out 8)

theorem result_eq_error {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hge : buildersCount m a ≤ builderIndexVal m a) :
    result m a status m' ↔ status = Status.INVALID_VALIDATOR_INDEX ∧ SameBytes m m' a.out 8 := by
  unfold result
  rw [ref_eq_error hge]
  simp

theorem result_eq_ok {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hlt : builderIndexVal m a < buildersCount m a) :
    result m a status m' ↔
      status = Status.OK ∧
      HoldsU64 m' a.out
        (if builderDepositEpoch m a (builderIndexVal m a) < finalizedCheckpointEpoch m a ∧
            builderWithdrawableEpoch m a (builderIndexVal m a) = farFutureEpoch
         then 1 else 0) := by
  unfold result
  rw [ref_eq_ok hlt]
  simp only [Except.ok.injEq, decide_eq_true_eq, exists_eq_left', reduceCtorEq, false_and,
    exists_false, or_false]

/-- Function contract for `lantern_is_active_builder` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_is_active_builder"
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

theorem spec_result_eq_error {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hge : buildersCount m a ≤ builderIndexVal m a) :
    spec.result m a status m' ↔ status = Status.INVALID_VALIDATOR_INDEX ∧ SameBytes m m' a.out 8 := by
  dsimp only [spec]
  exact result_eq_error hge

theorem spec_result_eq_ok {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hlt : builderIndexVal m a < buildersCount m a) :
    spec.result m a status m' ↔
      status = Status.OK ∧
      HoldsU64 m' a.out
        (if builderDepositEpoch m a (builderIndexVal m a) < finalizedCheckpointEpoch m a ∧
            builderWithdrawableEpoch m a (builderIndexVal m a) = farFutureEpoch
         then 1 else 0) := by
  dsimp only [spec]
  exact result_eq_ok hlt

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _
  dsimp only [spec, result]
  cases ref m a with
  | ok active =>
    rintro (⟨_, _, hs, _⟩ | ⟨_, h, _⟩)
    · rw [hs]; decide
    · simp at h
  | error e =>
    rintro (⟨_, h, _⟩ | ⟨_, _, hs, _⟩)
    · simp at h
    · rw [hs]; decide

end Lantern.Reference.IsActiveBuilder
