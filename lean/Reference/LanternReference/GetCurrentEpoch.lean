import LanternReference.Common
import LanternReference.ComputeEpochAtSlot
import EthLib.Consensus.Accessors

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_get_current_epoch` (`docs/reference/helpers.md`,
`EthLib.Consensus.getCurrentEpoch`).

Role: L1. Calls `lantern_compute_epoch_at_slot` across all 8 forks (`phase0`..`gloas`)
and both presets (`mainnet`/`minimal`). Status `LANTERN_OK` (0) always.
Arguments: `(state, out)` where `state` points to a `BeaconState` buffer
(preset-dependent fixed size ≥ `beaconStateMinBytes preset`) and `out` points to an
8-byte `u64` output buffer.
-/
namespace Lantern.Reference.GetCurrentEpoch

open Lantern.Reference Lantern.Contract Lantern.Models

/-- ABI and preset arguments of `lantern_get_current_epoch(state, out)`. -/
structure Args where
  preset : Preset
  state : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Extract the pointer argument list in core ABI order. -/
def argsList (a : Args) : List Nat := [a.state, a.out]

/-- Byte offset of `BeaconState.slot` (`include/types.inc`), invariant across all 8 forks and both presets. -/
def beaconStateSlotOffset : Nat := 0x30

/-- Minimum fixed-part byte size of a valid `BeaconState` (`phase0` fixed size). -/
def beaconStateMinBytes : Preset → Nat
  | .mainnet => 0x2901e8
  | .minimal => 0x1be8

private theorem readLE_lt (m : Memory) (a : Nat) : ∀ w, readLE m a w < 256 ^ w
  | 0 => by simp [readLE]
  | w + 1 => by
    have ih := readLE_lt m (a + 1) w
    have hb : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    simp only [readLE, Nat.pow_succ]
    omega

theorem u64At_lt (m : Memory) (a : Nat) : u64At m a < 2 ^ 64 := by
  have h := readLE_lt m a 8
  simpa [u64At] using h

private theorem not_since_altair {added : EthLib.Base.Fork}
    (later : .altair ≤ added) (since : added ≤ .phase0) : False :=
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (by decide : EthLib.Base.Fork.phase0 < .altair)
    (Nat.le_trans later since))

/-- Construct an `EthLib.Consensus.BeaconState` from memory at `a`, populating `slot` from
`a + beaconStateSlotOffset`. -/
def stateAt (p : Preset) (m : Memory) (a : Nat) :
    EthLib.Consensus.BeaconState (ComputeEpochAtSlot.toEthLibPreset p) .phase0 where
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
  previousEpochAttestations := fun _ => ⟨#[], by simp⟩
  currentEpochAttestations := fun _ => ⟨#[], by simp⟩
  previousEpochParticipation := fun s => (not_since_altair (by decide) s).elim
  currentEpochParticipation := fun s => (not_since_altair (by decide) s).elim
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  inactivityScores := fun s => (not_since_altair (by decide) s).elim
  currentSyncCommittee := fun s => (not_since_altair (by decide) s).elim
  nextSyncCommittee := fun s => (not_since_altair (by decide) s).elim
  latestExecutionPayloadHeader := fun d => (not_since_altair (by decide) d.1).elim
  latestBlockHash := fun s => (not_since_altair (by decide) s).elim
  nextWithdrawalIndex := fun s => (not_since_altair (by decide) s).elim
  nextWithdrawalValidatorIndex := fun s => (not_since_altair (by decide) s).elim
  historicalSummaries := fun s => (not_since_altair (by decide) s).elim
  depositRequestsStartIndex := fun d => (not_since_altair (by decide) d.1).elim
  depositBalanceToConsume := fun s => (not_since_altair (by decide) s).elim
  exitBalanceToConsume := fun s => (not_since_altair (by decide) s).elim
  earliestExitEpoch := fun s => (not_since_altair (by decide) s).elim
  consolidationBalanceToConsume := fun s => (not_since_altair (by decide) s).elim
  earliestConsolidationEpoch := fun s => (not_since_altair (by decide) s).elim
  pendingDeposits := fun s => (not_since_altair (by decide) s).elim
  pendingPartialWithdrawals := fun s => (not_since_altair (by decide) s).elim
  pendingConsolidations := fun s => (not_since_altair (by decide) s).elim
  proposerLookahead := fun s => (not_since_altair (by decide) s).elim
  builders := fun s => (not_since_altair (by decide) s).elim
  nextWithdrawalBuilderIndex := fun s => (not_since_altair (by decide) s).elim
  executionPayloadAvailability := fun s => (not_since_altair (by decide) s).elim
  builderPendingPayments := fun s => (not_since_altair (by decide) s).elim
  builderPendingWithdrawals := fun s => (not_since_altair (by decide) s).elim
  latestExecutionPayloadBid := fun s => (not_since_altair (by decide) s).elim
  payloadExpectedWithdrawals := fun s => (not_since_altair (by decide) s).elim
  ptcWindow := fun s => (not_since_altair (by decide) s).elim

/-- EthLib reference value for `lantern_get_current_epoch`:
`EthLib.Consensus.getCurrentEpoch (stateAt p m a)`. -/
def ref (p : Preset) (m : Memory) (a : Nat) : Nat :=
  (EthLib.Consensus.getCurrentEpoch (stateAt p m a)).toNat

theorem ref_eq_computeEpochAtSlot (p : Preset) (m : Memory) (a : Nat) :
    ref p m a = ComputeEpochAtSlot.ref p (u64At m (a + beaconStateSlotOffset)) :=
  rfl

theorem ref_eq_shift (p : Preset) (m : Memory) (a : Nat) :
    ref p m a = u64At m (a + beaconStateSlotOffset) >>> ComputeEpochAtSlot.log2SlotsPerEpoch p := by
  rw [ref_eq_computeEpochAtSlot]
  exact ComputeEpochAtSlot.ref_eq_shift p _ (u64At_lt m _)

theorem ref_lt (p : Preset) (m : Memory) (a : Nat) :
    ref p m a < 2 ^ 64 := by
  rw [ref_eq_computeEpochAtSlot]
  exact ComputeEpochAtSlot.ref_lt p _ (u64At_lt m _)

/-- Caller must:
- `state` is an 8-byte aligned, non-wrapping `BeaconState` buffer of at least
  `beaconStateMinBytes a.preset` bytes.
- `out` is an 8-byte aligned, non-wrapping 8-byte `u64` output buffer.
- `out` is byte-disjoint from `state`. -/
def entry (_m : Memory) (a : Args) : Prop :=
  a.state % 8 = 0 ∧ Fits a.state (beaconStateMinBytes a.preset) ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧
  Apart a.out 8 a.state (beaconStateMinBytes a.preset)

/-- Declared readable footprint: the `BeaconState` buffer (`beaconStateMinBytes a.preset` bytes). -/
def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state (beaconStateMinBytes a.preset) p

/-- Declared writable footprint: the 8-byte `out` buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

/-- Reference behaviour: always returns `LANTERN_OK` (0) and writes `EthLib.Consensus.getCurrentEpoch state`
as an 8-byte little-endian `u64` to `out`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref a.preset m a.state)

/-- Documented stack bound per ISA (`docs/reference/helpers.md`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 => 16
  | .riscv64 => 16

/-- Function contract for `lantern_get_current_epoch` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_get_current_epoch"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := ["lantern_compute_epoch_at_slot"]
  effects := fun _ _ _ effs => effs = []
  stackBound isa _ _ := stackBytes isa

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ h
  rw [h.1]
  decide

end Lantern.Reference.GetCurrentEpoch
