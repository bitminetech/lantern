import EthLib.Consensus.Transition.BuilderRequests
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_get_index_for_new_builder` (`docs/reference/block-processing.md`,
`EthLib.Consensus.getIndexForNewBuilder`).

Role: L1. Leaf function (`gloas` × `mainnet`/`minimal`). Status `LANTERN_OK` (0) always.
Arguments: `(state, out)` where `state` points to a `BeaconState` buffer (`gloas`)
and `out` points to an 8-byte `u64` receiving the first exited zero-balance builder
index, or `state.builders.count` if none exists.
-/
namespace Lantern.Reference.GetIndexForNewBuilder

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- ABI and preset arguments of `lantern_get_index_for_new_builder(state, out)`. -/
structure Args where
  preset : Preset
  state : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Pointer arguments in core ABI order (`state`, `out`). -/
def argsList (a : Args) : List Nat := [a.state, a.out]

/-- Map `Lantern.Models.Preset` to `EthLib.Consensus.Preset`. -/
def toEthLibPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => EthLib.Consensus.Preset.mainnet
  | .minimal => EthLib.Consensus.Preset.minimal

/-- `LOG2_SLOTS_PER_EPOCH` per preset (`include/{mainnet,minimal}/preset.inc`). -/
def log2SlotsPerEpoch : Preset → Nat
  | .mainnet => 5
  | .minimal => 3

/-- `SLOTS_PER_EPOCH` per preset (`32` on mainnet, `8` on minimal). -/
def slotsPerEpoch (p : Preset) : Nat :=
  (toEthLibPreset p).SLOTS_PER_EPOCH.toNat

theorem slotsPerEpoch_eq_pow (p : Preset) :
    slotsPerEpoch p = 2 ^ log2SlotsPerEpoch p := by
  cases p <;> rfl

/-- Byte offset of `BeaconState.slot` (`include/types.inc`). -/
def beaconStateSlotOffset : Nat := 0x30

/-- Byte offset of `BeaconState.builders` `PartRef` (`gloas`, `include/types.inc`). -/
def buildersOffset : Preset → Nat
  | .mainnet => 0x29c4f8
  | .minimal => 0x2978

/-- Byte offset of `BeaconState.builders.count` (`gloas`). -/
def buildersCountOffset (p : Preset) : Nat :=
  buildersOffset p + 8

/-- Minimum fixed-part byte span of `BeaconState` covering `slot` and `builders`. -/
def beaconStateMinBytes (p : Preset) : Nat :=
  buildersCountOffset p + 8

/-- Size in bytes of one `Builder` record (`Builder__mem` in `include/types.inc`). -/
def builderMemBytes : Nat := 0x60

/-- Byte offset of `Builder.balance` within `Builder`. -/
def builderBalanceOffset : Nat := 0x48

/-- Byte offset of `Builder.withdrawable_epoch` within `Builder`. -/
def builderWithdrawableEpochOffset : Nat := 0x58

/-- Read `state.slot` from memory. -/
def stateSlot (m : Memory) (a : Args) : Nat :=
  u64At m (a.state + beaconStateSlotOffset)

/-- Current epoch of `state` (`EthLib.Consensus.getCurrentEpoch`). -/
def currentEpoch (m : Memory) (a : Args) : Nat :=
  stateSlot m a / slotsPerEpoch a.preset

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

theorem currentEpoch_eq_shift (m : Memory) (a : Args) :
    currentEpoch m a = stateSlot m a >>> log2SlotsPerEpoch a.preset := by
  rw [currentEpoch, slotsPerEpoch_eq_pow, Nat.shiftRight_eq_div_pow]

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
      (u64At m (a + u64At m (a + buildersOffset p) + builderMemBytes * i + builderBalanceOffset))
    withdrawableEpoch := UInt64.ofNat
      (u64At m (a + u64At m (a + buildersOffset p) + builderMemBytes * i + builderWithdrawableEpochOffset)) }

/-- Construct an `EthLib.Consensus.BeaconState (toEthLibPreset p) .glamsterdam` from
memory at `a`, carrying `slot` and `builders`. -/
def stateAt (p : Preset) (m : Memory) (a : Nat) :
    EthLib.Consensus.BeaconState (toEthLibPreset p) .glamsterdam where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := UInt64.ofNat (u64At m (a + beaconStateSlotOffset))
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

/-- EthLib reference value: `EthLib.Consensus.getIndexForNewBuilder`. -/
def newBuilderIndex (m : Memory) (a : Args) : Nat :=
  EthLib.Consensus.getIndexForNewBuilder (stateAt a.preset m a.state) (by decide)

/-- Tail-free remaining-count recurrence matching the assembly loop starting at `idx`
with `rem` builders remaining (`idx + rem = buildersCount m a`). -/
def findRem (m : Memory) (a : Args) : Nat → Nat → Nat
  | idx, 0 => idx
  | idx, rem + 1 =>
    if builderWithdrawableEpoch m a idx ≤ currentEpoch m a ∧ builderBalance m a idx = 0 then
      idx
    else
      findRem m a (idx + 1) rem

private theorem stateAt_slot (p : Preset) (m : Memory) (a : Nat) :
    (stateAt p m a).slot = UInt64.ofNat (u64At m (a + beaconStateSlotOffset)) := rfl

private theorem stateAt_builders (p : Preset) (m : Memory) (a : Nat) :
    ((stateAt p m a).builders (by decide)).data =
      Array.ofFn fun i : Fin (u64At m (a + buildersCountOffset p)) => builderAt p m a i.val := rfl

private theorem getCurrentEpoch_stateAt (m : Memory) (a : Args) :
    (EthLib.Consensus.getCurrentEpoch (stateAt a.preset m a.state)).toNat = currentEpoch m a := by
  unfold EthLib.Consensus.getCurrentEpoch EthLib.Consensus.computeEpochAtSlot
  rw [stateAt_slot, UInt64.toNat_div, UInt64.toNat_ofNat_of_lt' (u64At_lt m _)]
  rfl

private theorem uint64_beq_zero_eq (x : UInt64) : (x == (0 : UInt64)) = decide (x.toNat = 0) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; rw [h]; rfl
  · intro h
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    exact h

private theorem isReusableBuilder_stateAt (m : Memory) (a : Args) (i : Fin (buildersCount m a)) :
    EthLib.Consensus.isReusableBuilder (EthLib.Consensus.getCurrentEpoch (stateAt a.preset m a.state))
      (((stateAt a.preset m a.state).builders (by decide)).data[i.val]'(by
        rw [stateAt_builders, Array.size_ofFn]; exact i.isLt)) =
    decide (builderWithdrawableEpoch m a i.val ≤ currentEpoch m a ∧ builderBalance m a i.val = 0) := by
  unfold EthLib.Consensus.isReusableBuilder
  have hcur : (EthLib.Consensus.getCurrentEpoch (stateAt a.preset m a.state)).toNat = currentEpoch m a :=
    getCurrentEpoch_stateAt m a
  have hwe : ((((stateAt a.preset m a.state).builders (by decide)).data[i.val]'(by
      rw [stateAt_builders, Array.size_ofFn]; exact i.isLt)).withdrawableEpoch).toNat =
      builderWithdrawableEpoch m a i.val := by
    simp only [stateAt_builders, Array.getElem_ofFn]
    exact UInt64.toNat_ofNat_of_lt' (u64At_lt m _)
  have hbal : ((((stateAt a.preset m a.state).builders (by decide)).data[i.val]'(by
      rw [stateAt_builders, Array.size_ofFn]; exact i.isLt)).balance).toNat =
      builderBalance m a i.val := by
    simp only [stateAt_builders, Array.getElem_ofFn]
    exact UInt64.toNat_ofNat_of_lt' (u64At_lt m _)
  have h1 : ((((stateAt a.preset m a.state).builders (by decide)).data[i.val]'(by
      rw [stateAt_builders, Array.size_ofFn]; exact i.isLt)).withdrawableEpoch ≤
      EthLib.Consensus.getCurrentEpoch (stateAt a.preset m a.state)) ↔
      builderWithdrawableEpoch m a i.val ≤ currentEpoch m a := by
    change _ ≤ _ ↔ _
    rw [UInt64.le_iff_toNat_le, hwe, hcur]
  rw [uint64_beq_zero_eq, hbal]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, h1]

private theorem findIdxLoop_eq_findRem (m : Memory) (a : Args) :
    ∀ rem idx, idx + rem = buildersCount m a →
      (Array.findIdx?.loop
        (EthLib.Consensus.isReusableBuilder (EthLib.Consensus.getCurrentEpoch (stateAt a.preset m a.state)))
        ((stateAt a.preset m a.state).builders (by decide)).data idx).getD (buildersCount m a) =
      findRem m a idx rem := by
  intro rem
  induction rem with
  | zero =>
    intro idx hsum
    have hge : ¬(idx < ((stateAt a.preset m a.state).builders (by decide)).data.size) := by
      rw [stateAt_builders, Array.size_ofFn]
      change ¬(idx < buildersCount m a)
      omega
    unfold Array.findIdx?.loop
    rw [dite_eq_right hge]
    dsimp [Option.getD, findRem]
    omega
  | succ rem ih =>
    intro idx hsum
    have hlt : idx < ((stateAt a.preset m a.state).builders (by decide)).data.size := by
      rw [stateAt_builders, Array.size_ofFn]
      change idx < buildersCount m a
      omega
    unfold Array.findIdx?.loop
    rw [dite_eq_left hlt]
    have hidx : idx < buildersCount m a := by omega
    rw [isReusableBuilder_stateAt m a ⟨idx, hidx⟩]
    dsimp only [findRem]
    by_cases hcond : builderWithdrawableEpoch m a idx ≤ currentEpoch m a ∧ builderBalance m a idx = 0
    · simp [hcond]
    · simp only [hcond, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih (idx + 1) (by omega)

theorem newBuilderIndex_eq_findRem (m : Memory) (a : Args) :
    newBuilderIndex m a = findRem m a 0 (buildersCount m a) := by
  unfold newBuilderIndex EthLib.Consensus.getIndexForNewBuilder Array.findIdx?
  dsimp only
  have hsz : ((stateAt a.preset m a.state).builders (by decide)).data.size = buildersCount m a := by
    rw [stateAt_builders, Array.size_ofFn]
    rfl
  change (Array.findIdx?.loop
      (EthLib.Consensus.isReusableBuilder (EthLib.Consensus.getCurrentEpoch (stateAt a.preset m a.state)))
      ((stateAt a.preset m a.state).builders (by decide)).data 0).getD
      ((stateAt a.preset m a.state).builders (by decide)).data.size = findRem m a 0 (buildersCount m a)
  rw [hsz]
  exact findIdxLoop_eq_findRem m a (buildersCount m a) 0 (by omega)

theorem findRem_le (m : Memory) (a : Args) :
    ∀ rem idx, findRem m a idx rem ≤ idx + rem
  | 0, idx => by simp [findRem]
  | rem + 1, idx => by
    simp only [findRem]
    split
    · omega
    · have := findRem_le m a rem (idx + 1)
      omega

theorem newBuilderIndex_le (m : Memory) (a : Args) :
    newBuilderIndex m a ≤ buildersCount m a := by
  rw [newBuilderIndex_eq_findRem]
  simpa using findRem_le m a (buildersCount m a) 0

theorem newBuilderIndex_lt (m : Memory) (a : Args) :
    newBuilderIndex m a < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (newBuilderIndex_le m a) (u64At_lt m _)

/-- Caller must:
- `state` is an 8-byte aligned, non-wrapping `BeaconState` (`gloas`) buffer covering its
  fixed fields through `builders` (`Fits state (beaconStateMinBytes a.preset)`).
- `state.builders` `PartRef` points to an 8-byte aligned, non-wrapping `Builder` array
  after the fixed prefix (`buildersPartOffset m a % 8 = 0`,
  `beaconStateMinBytes a.preset ≤ buildersPartOffset m a`, and
  `Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a)`).
- `out` is an 8-byte aligned, non-wrapping 8-byte `u64` output buffer (`Fits out 8`).
- `out` is byte-disjoint from `state`'s fixed prefix and `state.builders` array. -/
def entry (m : Memory) (a : Args) : Prop :=
  a.state % 8 = 0 ∧ Fits a.state (beaconStateMinBytes a.preset) ∧
  buildersPartOffset m a % 8 = 0 ∧ beaconStateMinBytes a.preset ≤ buildersPartOffset m a ∧
  Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧
  Apart a.out 8 a.state (beaconStateMinBytes a.preset) ∧
  Apart a.out 8 (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a)

/-- Declared readable footprint: the `state` fixed prefix and `state.builders` array. -/
def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state (beaconStateMinBytes a.preset) p ∨
  Within (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) p

/-- Declared writable footprint: the 8-byte `out` buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

/-- Reference behaviour: always returns `LANTERN_OK` (`0`) and writes the first
reusable builder index (or `state.builders.count`) matching
`EthLib.Consensus.getIndexForNewBuilder` as an 8-byte little-endian `u64` to `out`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (newBuilderIndex m a)

/-- Function contract for `lantern_get_index_for_new_builder` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_get_index_for_new_builder"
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

end Lantern.Reference.GetIndexForNewBuilder
