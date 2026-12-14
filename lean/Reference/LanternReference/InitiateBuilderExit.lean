import EthLib.Consensus.Builders
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_initiate_builder_exit` (`docs/reference/block-processing.md`,
`EthLib.Consensus.initiateBuilderExit`).

Role: L1. Leaf function (`<fork>.o`, gloas × 2 presets).
Arguments: `(state, builder_index, config, result)` where `state` points to a
`BeaconState` buffer (`gloas`), `builder_index` points to an 8-byte `u64`,
`config` points to a `Config` buffer (`CONFIG_SIZE = 1928`), and `result` points to an
8-byte `Result` (`u64`). Always returns `LANTERN_OK` (`0`):
- When `builder_index ≥ state.builders.count`: writes `LANTERN_INVALID_VALIDATOR_INDEX`
  (`31`) to `*result` and leaves `state` unchanged.
- When `builder_index < state.builders.count` and
  `get_current_epoch(state) + config.MIN_BUILDER_WITHDRAWABILITY_DELAY ≥ 2^64`:
  writes `LANTERN_INVALID_OVERFLOW` (`4`) to `*result` and leaves `state` unchanged.
- Otherwise: writes `LANTERN_VALID` (`0`) to `*result`, updates
  `state.builders[builder_index].withdrawable_epoch` to
  `get_current_epoch(state) + config.MIN_BUILDER_WITHDRAWABILITY_DELAY`, and preserves
  all other bytes of `state`.
-/
namespace Lantern.Reference.InitiateBuilderExit

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- ABI and preset arguments of
`lantern_initiate_builder_exit(state, builder_index, config, result)`. -/
structure Args where
  preset : Preset
  state : Nat
  builderIndex : Nat
  config : Nat
  result : Nat
  deriving DecidableEq, Repr

/-- Pointer arguments in core ABI order (`state`, `builder_index`, `config`, `result`). -/
def argsList (a : Args) : List Nat := [a.state, a.builderIndex, a.config, a.result]

/-- Map `Lantern.Models.Preset` to `EthLib.Consensus.Preset`. -/
def toEthLibPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => EthLib.Consensus.Preset.mainnet
  | .minimal => EthLib.Consensus.Preset.minimal

/-- Byte offset of `BeaconState.slot` (`include/types.inc`). -/
def stateSlotOffset : Nat := 0x30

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

/-- Byte offset of `Builder.withdrawable_epoch` within `Builder`. -/
def builderWithdrawableEpochOffset : Nat := 0x58

/-- `LOG2_SLOTS_PER_EPOCH` (`include/lantern.inc`, `5` mainnet / `3` minimal). -/
def log2SlotsPerEpoch : Preset → Nat
  | .mainnet => 5
  | .minimal => 3

/-- `SLOTS_PER_EPOCH` (`include/mainnet/preset.inc`, `include/minimal/preset.inc`). -/
def slotsPerEpoch : Preset → Nat
  | .mainnet => 32
  | .minimal => 8

/-- Byte offset of `MIN_BUILDER_WITHDRAWABILITY_DELAY` in `Config`
(`CONFIG_MIN_BUILDER_WITHDRAWABILITY_DELAY` in `include/lantern.inc`). -/
def configMinBuilderWithdrawabilityDelayOffset : Nat := 1312

/-- Total byte size of `Config` (`CONFIG_SIZE` in `include/lantern.inc`). -/
def CONFIG_SIZE : Nat := 1928

/-- `LANTERN_VALID` (`0`, `include/lantern.inc`). -/
def validResult : Nat := 0

/-- Read `*builder_index` from memory. -/
def builderIndexVal (m : Memory) (a : Args) : Nat :=
  u64At m a.builderIndex

/-- Read `state.slot` from memory. -/
def stateSlot (m : Memory) (a : Args) : Nat :=
  u64At m (a.state + stateSlotOffset)

/-- Current epoch `state.slot / SLOTS_PER_EPOCH`. -/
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

/-- Read `config.MIN_BUILDER_WITHDRAWABILITY_DELAY` from memory. -/
def minBuilderWithdrawabilityDelay (m : Memory) (a : Args) : Nat :=
  u64At m (a.config + configMinBuilderWithdrawabilityDelayOffset)

theorem currentEpoch_eq_shiftRight (m : Memory) (a : Args) :
    currentEpoch m a = stateSlot m a >>> log2SlotsPerEpoch a.preset := by
  unfold currentEpoch slotsPerEpoch log2SlotsPerEpoch
  cases a.preset <;> simp [Nat.shiftRight_eq_div_pow]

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

theorem currentEpoch_lt (m : Memory) (a : Args) : currentEpoch m a < 2 ^ 64 := by
  unfold currentEpoch stateSlot
  have hs := u64At_lt m (a.state + stateSlotOffset)
  cases a.preset <;> simp only [slotsPerEpoch] <;> omega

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
    withdrawableEpoch := UInt64.ofNat
      (u64At m (a + u64At m (a + buildersOffset p) + builderMemBytes * i + builderWithdrawableEpochOffset)) }

/-- Construct an `EthLib.Consensus.BeaconState (toEthLibPreset p) .glamsterdam` from
memory at `a`, carrying `slot` and `builders`. -/
def stateAt (p : Preset) (m : Memory) (a : Nat) :
    EthLib.Consensus.BeaconState (toEthLibPreset p) .glamsterdam where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := UInt64.ofNat (u64At m (a + stateSlotOffset))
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

/-- Construct an `EthLib.Consensus.Config` carrying `MIN_BUILDER_WITHDRAWABILITY_DELAY`. -/
def configAt (m : Memory) (a : Nat) : EthLib.Consensus.Config :=
  { EthLib.Consensus.Config.mainnet with
    MIN_BUILDER_WITHDRAWABILITY_DELAY :=
      UInt64.ofNat (u64At m (a + configMinBuilderWithdrawabilityDelayOffset)) }

private theorem gloasLe : EthLib.Base.Fork.glamsterdam ≤ EthLib.Base.Fork.glamsterdam := by decide

/-- EthLib reference transition for `lantern_initiate_builder_exit`. -/
def ref (m : Memory) (a : Args) :
    Except EthLib.Consensus.AccessorError
      (EthLib.Consensus.BeaconState (toEthLibPreset a.preset) .glamsterdam) :=
  EthLib.Consensus.initiateBuilderExit (configAt m a.config) (stateAt a.preset m a.state)
    gloasLe (UInt64.ofNat (builderIndexVal m a))

/-- Expected updated `withdrawable_epoch` (or `AccessorError`) extracted from `ref`. -/
def expectedWithdrawableEpoch (m : Memory) (a : Args) :
    Except EthLib.Consensus.AccessorError Nat :=
  (ref m a).map fun s' =>
    ((s'.builders gloasLe).data[builderIndexVal m a]?.map (·.withdrawableEpoch.toNat)).getD 0

private theorem stateAt_slot (p : Preset) (m : Memory) (a : Nat) :
    (stateAt p m a).slot = UInt64.ofNat (u64At m (a + stateSlotOffset)) := rfl

private theorem stateAt_builders (p : Preset) (m : Memory) (a : Nat) :
    ((stateAt p m a).builders gloasLe).data =
      Array.ofFn fun i : Fin (u64At m (a + buildersCountOffset p)) => builderAt p m a i.val := rfl

private theorem stateAt_builders_size (p : Preset) (m : Memory) (a : Nat) :
    ((stateAt p m a).builders gloasLe).data.size = u64At m (a + buildersCountOffset p) := by
  rw [stateAt_builders, Array.size_ofFn]

private theorem stateAt_getCurrentEpoch_toNat (p : Preset) (m : Memory) (a : Args)
    (hp : a.preset = p) :
    (EthLib.Consensus.getCurrentEpoch (stateAt p m a.state)).toNat = currentEpoch m a := by
  subst hp
  unfold EthLib.Consensus.getCurrentEpoch EthLib.Consensus.computeEpochAtSlot currentEpoch stateSlot
  rw [stateAt_slot]
  have hslot : (UInt64.ofNat (u64At m (a.state + stateSlotOffset))).toNat =
      u64At m (a.state + stateSlotOffset) :=
    UInt64.toNat_ofNat_of_lt' (u64At_lt m _)
  have hslots : (toEthLibPreset a.preset).SLOTS_PER_EPOCH.toNat = slotsPerEpoch a.preset := by
    cases a.preset <;> decide
  rw [UInt64.toNat_div, hslot, hslots]

private theorem configAt_delay_toNat (m : Memory) (a : Args) :
    (configAt m a.config).MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat =
      minBuilderWithdrawabilityDelay m a := by
  simp [configAt, minBuilderWithdrawabilityDelay, UInt64.toNat_ofNat_of_lt' (u64At_lt m _)]

private theorem initiateBuilderExit_map_eq {p : Preset}
    (config : EthLib.Consensus.Config)
    (s : EthLib.Consensus.BeaconState (toEthLibPreset p) .glamsterdam)
    (index : EthLib.Consensus.BuilderIndex) :
    ((EthLib.Consensus.initiateBuilderExit config s gloasLe index).map fun s' =>
      ((s'.builders gloasLe).data[index.toNat]?.map (·.withdrawableEpoch.toNat)).getD 0) =
    match (s.builders gloasLe).data[index.toNat]? with
    | none => .error (.builderIndexOutOfRange index)
    | some _ =>
      (EthLib.Consensus.liftArith
        (EthLib.Base.Uint64.addChecked (EthLib.Consensus.getCurrentEpoch s)
          config.MIN_BUILDER_WITHDRAWABILITY_DELAY)).map fun w => w.toNat := by
  unfold EthLib.Consensus.initiateBuilderExit EthLib.Consensus.getBuilder
  cases hget : (s.builders gloasLe).data[index.toNat]? with
  | none => rfl
  | some b =>
    have hlt : index.toNat < (s.builders gloasLe).data.size :=
      (Array.getElem?_eq_some_iff.mp hget).1
    dsimp only [Bind.bind, Except.bind]
    cases hadd : EthLib.Consensus.liftArith
        (EthLib.Base.Uint64.addChecked (EthLib.Consensus.getCurrentEpoch s)
          config.MIN_BUILDER_WITHDRAWABILITY_DELAY) with
    | error e => rfl
    | ok w =>
      dsimp only [Except.map]
      unfold EthLib.Consensus.BeaconState.setBuilder EthLib.Consensus.BeaconState.putBuilder
      simp only [hlt, ↓reduceDIte, Array.getElem?_set_self hlt, Option.map_some,
        Option.getD_some]

theorem expectedWithdrawableEpoch_outOfRange {m : Memory} {a : Args}
    (hge : buildersCount m a ≤ builderIndexVal m a) :
    expectedWithdrawableEpoch m a =
      .error (.builderIndexOutOfRange (UInt64.ofNat (builderIndexVal m a))) := by
  have hidx_lt : builderIndexVal m a < 2 ^ 64 := u64At_lt m a.builderIndex
  have hidxNat : (UInt64.ofNat (builderIndexVal m a)).toNat = builderIndexVal m a :=
    UInt64.toNat_ofNat_of_lt' hidx_lt
  have hsz : ((stateAt a.preset m a.state).builders gloasLe).data.size = buildersCount m a :=
    stateAt_builders_size a.preset m a.state
  have hnot : ¬((UInt64.ofNat (builderIndexVal m a)).toNat <
      ((stateAt a.preset m a.state).builders gloasLe).data.size) := by
    rw [hidxNat, hsz]; omega
  have hmap := initiateBuilderExit_map_eq (configAt m a.config) (stateAt a.preset m a.state)
    (UInt64.ofNat (builderIndexVal m a))
  rw [hidxNat] at hmap
  unfold expectedWithdrawableEpoch ref
  rw [hmap, ← hidxNat, Array.getElem?_eq_none (Nat.le_of_not_lt hnot)]

theorem expectedWithdrawableEpoch_overflow {m : Memory} {a : Args}
    (hlt : builderIndexVal m a < buildersCount m a)
    (hov : 2 ^ 64 ≤ currentEpoch m a + minBuilderWithdrawabilityDelay m a) :
    expectedWithdrawableEpoch m a = .error (.arith .overflow) := by
  have hidx_lt : builderIndexVal m a < 2 ^ 64 := u64At_lt m a.builderIndex
  have hidxNat : (UInt64.ofNat (builderIndexVal m a)).toNat = builderIndexVal m a :=
    UInt64.toNat_ofNat_of_lt' hidx_lt
  have hsz : ((stateAt a.preset m a.state).builders gloasLe).data.size = buildersCount m a :=
    stateAt_builders_size a.preset m a.state
  have hlt' : (UInt64.ofNat (builderIndexVal m a)).toNat <
      ((stateAt a.preset m a.state).builders gloasLe).data.size := by
    rw [hidxNat, hsz]; exact hlt
  have hepoch := stateAt_getCurrentEpoch_toNat a.preset m a rfl
  have hdelay := configAt_delay_toNat m a
  have hge : ¬((EthLib.Consensus.getCurrentEpoch (stateAt a.preset m a.state)).toNat +
      (configAt m a.config).MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64) := by
    rw [hepoch, hdelay]; omega
  have hadd : EthLib.Base.Uint64.addChecked
      (EthLib.Consensus.getCurrentEpoch (stateAt a.preset m a.state))
      (configAt m a.config).MIN_BUILDER_WITHDRAWABILITY_DELAY = .error .overflow := by
    unfold EthLib.Base.Uint64.addChecked
    simp only [hge, ↓reduceIte]
  have hmap := initiateBuilderExit_map_eq (configAt m a.config) (stateAt a.preset m a.state)
    (UInt64.ofNat (builderIndexVal m a))
  rw [hidxNat] at hmap
  unfold expectedWithdrawableEpoch ref
  rw [hmap, ← hidxNat, Array.getElem?_eq_getElem hlt']
  dsimp only
  unfold EthLib.Consensus.liftArith
  rw [hadd]
  rfl

theorem expectedWithdrawableEpoch_ok {m : Memory} {a : Args}
    (hlt : builderIndexVal m a < buildersCount m a)
    (hok : currentEpoch m a + minBuilderWithdrawabilityDelay m a < 2 ^ 64) :
    expectedWithdrawableEpoch m a =
      .ok (currentEpoch m a + minBuilderWithdrawabilityDelay m a) := by
  have hidx_lt : builderIndexVal m a < 2 ^ 64 := u64At_lt m a.builderIndex
  have hidxNat : (UInt64.ofNat (builderIndexVal m a)).toNat = builderIndexVal m a :=
    UInt64.toNat_ofNat_of_lt' hidx_lt
  have hsz : ((stateAt a.preset m a.state).builders gloasLe).data.size = buildersCount m a :=
    stateAt_builders_size a.preset m a.state
  have hlt' : (UInt64.ofNat (builderIndexVal m a)).toNat <
      ((stateAt a.preset m a.state).builders gloasLe).data.size := by
    rw [hidxNat, hsz]; exact hlt
  have hepoch := stateAt_getCurrentEpoch_toNat a.preset m a rfl
  have hdelay := configAt_delay_toNat m a
  have hsum_lt : (EthLib.Consensus.getCurrentEpoch (stateAt a.preset m a.state)).toNat +
      (configAt m a.config).MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 := by
    rw [hepoch, hdelay]; exact hok
  let wEpoch : UInt64 := UInt64.ofNat
    ((EthLib.Consensus.getCurrentEpoch (stateAt a.preset m a.state)).toNat +
      (configAt m a.config).MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat)
  have hadd : EthLib.Base.Uint64.addChecked
      (EthLib.Consensus.getCurrentEpoch (stateAt a.preset m a.state))
      (configAt m a.config).MIN_BUILDER_WITHDRAWABILITY_DELAY = .ok wEpoch := by
    unfold EthLib.Base.Uint64.addChecked
    simp only [hsum_lt, ↓reduceIte]
    rfl
  have hmap := initiateBuilderExit_map_eq (configAt m a.config) (stateAt a.preset m a.state)
    (UInt64.ofNat (builderIndexVal m a))
  rw [hidxNat] at hmap
  unfold expectedWithdrawableEpoch ref
  rw [hmap, ← hidxNat, Array.getElem?_eq_getElem hlt']
  dsimp only
  unfold EthLib.Consensus.liftArith
  rw [hadd]
  simp only [Except.mapError, Except.map, wEpoch, hepoch, hdelay,
    UInt64.toNat_ofNat_of_lt' hok]

/-- Caller must:
- `state` is an 8-byte aligned, non-wrapping `BeaconState` (`gloas`) buffer covering its
  fixed fields through `builders` (`Fits state (beaconStateMinBytes a.preset)`).
- `state.builders` `PartRef` points to an 8-byte aligned, non-wrapping `Builder` array
  after the fixed prefix (`buildersPartOffset m a % 8 = 0`,
  `beaconStateMinBytes a.preset ≤ buildersPartOffset m a`, and
  `Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a)`).
- `builderIndex` is an 8-byte aligned, non-wrapping 8-byte `u64` buffer (`Fits builderIndex 8`).
- `config` is an 8-byte aligned, non-wrapping `CONFIG_SIZE`-byte `Config` buffer (`Fits config CONFIG_SIZE`).
- `result` is an 8-byte aligned, non-wrapping 8-byte `Result` (`u64`) output buffer (`Fits result 8`).
- `state` (fixed prefix + `builders` array) and `result` are byte-disjoint from all other arguments. -/
def entry (m : Memory) (a : Args) : Prop :=
  a.state % 8 = 0 ∧ Fits a.state (beaconStateMinBytes a.preset) ∧
  buildersPartOffset m a % 8 = 0 ∧ beaconStateMinBytes a.preset ≤ buildersPartOffset m a ∧
  Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) ∧
  a.builderIndex % 8 = 0 ∧ Fits a.builderIndex 8 ∧
  a.config % 8 = 0 ∧ Fits a.config CONFIG_SIZE ∧
  a.result % 8 = 0 ∧ Fits a.result 8 ∧
  Apart a.result 8 a.state (beaconStateMinBytes a.preset) ∧
  Apart a.result 8 (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) ∧
  Apart a.result 8 a.builderIndex 8 ∧
  Apart a.result 8 a.config CONFIG_SIZE ∧
  Apart a.state (beaconStateMinBytes a.preset) a.builderIndex 8 ∧
  Apart a.state (beaconStateMinBytes a.preset) a.config CONFIG_SIZE ∧
  Apart (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) a.builderIndex 8 ∧
  Apart (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) a.config CONFIG_SIZE

/-- Declared readable footprint: `state` fixed prefix, `state.builders` array,
`builderIndex`, and `config`. -/
def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state (beaconStateMinBytes a.preset) p ∨
  Within (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) p ∨
  Within a.builderIndex 8 p ∨
  Within a.config CONFIG_SIZE p

/-- Declared writable footprint: `result` and (when `builder_index < builders.count`)
`state.builders[builder_index].withdrawable_epoch`. -/
def writable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.result 8 p ∨
  (builderIndexVal m a < buildersCount m a ∧
    Within (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) 8 p)

/-- Declared portable `state` footprint: `state` fixed prefix and `state.builders` array. -/
def stateFootprint (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state (beaconStateMinBytes a.preset) p ∨
  Within (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) p

/-- Reference behaviour matching `EthLib.Consensus.initiateBuilderExit`:
Always returns `LANTERN_OK` (`0`), writing `Result` to `result` and updating
`state.builders[builder_index].withdrawable_epoch` iff valid and non-overflowing. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧
  match expectedWithdrawableEpoch m a with
  | .ok wEpoch =>
    HoldsU64 m' a.result validResult ∧
    HoldsU64 m' (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) wEpoch ∧
    SameBytes m m' a.state (beaconStateMinBytes a.preset) ∧
    (∀ i, i < builderMemBytes * buildersCount m a →
      ¬(builderMemBytes * builderIndexVal m a + builderWithdrawableEpochOffset ≤ i ∧
        i < builderMemBytes * builderIndexVal m a + builderWithdrawableEpochOffset + 8) →
      m' (addr (a.state + buildersPartOffset m a + i)) =
        m (addr (a.state + buildersPartOffset m a + i)))
  | .error (.arith _) =>
    HoldsU64 m' a.result Status.INVALID_OVERFLOW ∧
    SameBytes m m' a.state (beaconStateMinBytes a.preset) ∧
    SameBytes m m' (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a)
  | .error _ =>
    HoldsU64 m' a.result Status.INVALID_VALIDATOR_INDEX ∧
    SameBytes m m' a.state (beaconStateMinBytes a.preset) ∧
    SameBytes m m' (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a)

theorem result_eq_outOfRange {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hge : buildersCount m a ≤ builderIndexVal m a) :
    result m a status m' ↔
      status = Status.OK ∧
      HoldsU64 m' a.result Status.INVALID_VALIDATOR_INDEX ∧
      SameBytes m m' a.state (beaconStateMinBytes a.preset) ∧
      SameBytes m m' (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) := by
  unfold result
  rw [expectedWithdrawableEpoch_outOfRange hge]

theorem result_eq_overflow {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hlt : builderIndexVal m a < buildersCount m a)
    (hov : 2 ^ 64 ≤ currentEpoch m a + minBuilderWithdrawabilityDelay m a) :
    result m a status m' ↔
      status = Status.OK ∧
      HoldsU64 m' a.result Status.INVALID_OVERFLOW ∧
      SameBytes m m' a.state (beaconStateMinBytes a.preset) ∧
      SameBytes m m' (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) := by
  unfold result
  rw [expectedWithdrawableEpoch_overflow hlt hov]

theorem result_eq_ok {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hlt : builderIndexVal m a < buildersCount m a)
    (hok : currentEpoch m a + minBuilderWithdrawabilityDelay m a < 2 ^ 64) :
    result m a status m' ↔
      status = Status.OK ∧
      HoldsU64 m' a.result validResult ∧
      HoldsU64 m' (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset)
        (currentEpoch m a + minBuilderWithdrawabilityDelay m a) ∧
      SameBytes m m' a.state (beaconStateMinBytes a.preset) ∧
      (∀ i, i < builderMemBytes * buildersCount m a →
        ¬(builderMemBytes * builderIndexVal m a + builderWithdrawableEpochOffset ≤ i ∧
          i < builderMemBytes * builderIndexVal m a + builderWithdrawableEpochOffset + 8) →
        m' (addr (a.state + buildersPartOffset m a + i)) =
          m (addr (a.state + buildersPartOffset m a + i))) := by
  unfold result
  rw [expectedWithdrawableEpoch_ok hlt hok]

/-- Function contract for `lantern_initiate_builder_exit` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_initiate_builder_exit"
  entry := entry
  readable := readable
  writable := writable
  state := stateFootprint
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

theorem spec_result_eq_outOfRange {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hge : buildersCount m a ≤ builderIndexVal m a) :
    spec.result m a status m' ↔
      status = Status.OK ∧
      HoldsU64 m' a.result Status.INVALID_VALIDATOR_INDEX ∧
      SameBytes m m' a.state (beaconStateMinBytes a.preset) ∧
      SameBytes m m' (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) := by
  dsimp only [spec]
  exact result_eq_outOfRange hge

theorem spec_result_eq_overflow {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hlt : builderIndexVal m a < buildersCount m a)
    (hov : 2 ^ 64 ≤ currentEpoch m a + minBuilderWithdrawabilityDelay m a) :
    spec.result m a status m' ↔
      status = Status.OK ∧
      HoldsU64 m' a.result Status.INVALID_OVERFLOW ∧
      SameBytes m m' a.state (beaconStateMinBytes a.preset) ∧
      SameBytes m m' (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) := by
  dsimp only [spec]
  exact result_eq_overflow hlt hov

theorem spec_result_eq_ok {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hlt : builderIndexVal m a < buildersCount m a)
    (hok : currentEpoch m a + minBuilderWithdrawabilityDelay m a < 2 ^ 64) :
    spec.result m a status m' ↔
      status = Status.OK ∧
      HoldsU64 m' a.result validResult ∧
      HoldsU64 m' (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset)
        (currentEpoch m a + minBuilderWithdrawabilityDelay m a) ∧
      SameBytes m m' a.state (beaconStateMinBytes a.preset) ∧
      (∀ i, i < builderMemBytes * buildersCount m a →
        ¬(builderMemBytes * builderIndexVal m a + builderWithdrawableEpochOffset ≤ i ∧
          i < builderMemBytes * builderIndexVal m a + builderWithdrawableEpochOffset + 8) →
        m' (addr (a.state + buildersPartOffset m a + i)) =
          m (addr (a.state + buildersPartOffset m a + i))) := by
  dsimp only [spec]
  exact result_eq_ok hlt hok

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ h
  dsimp only [spec, result] at h
  rw [h.1]
  decide

end Lantern.Reference.InitiateBuilderExit
