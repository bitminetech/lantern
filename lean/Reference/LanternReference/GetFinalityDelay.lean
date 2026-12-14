import LanternReference.Common
import LanternReference.GetCurrentEpoch
import LanternReference.GetPreviousEpoch
import EthLib.Consensus.Transition.EpochRewards

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_get_finality_delay` (`docs/reference/helpers.md`,
`EthLib.Consensus.getFinalityDelay`).

Role: L1. Calls `lantern_get_previous_epoch` across all 8 forks (`phase0`..`gloas`)
and both presets (`mainnet`/`minimal`). Status `LANTERN_OK` (0) always.
Arguments: `(state, out)` where `state` points to a `BeaconState` buffer
(preset-dependent fixed size ≥ `GetCurrentEpoch.beaconStateMinBytes preset`) and `out`
points to an 8-byte `u64` output buffer.
-/
namespace Lantern.Reference.GetFinalityDelay

open Lantern.Reference Lantern.Contract Lantern.Models

/-- ABI and preset arguments of `lantern_get_finality_delay(state, out)`. -/
structure Args where
  preset : Preset
  state : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Extract the pointer argument list in core ABI order. -/
def argsList (a : Args) : List Nat := [a.state, a.out]

/-- Byte offset of `BeaconState.finalized_checkpoint.epoch` (`include/types.inc`),
invariant across all 8 forks (`phase0`..`gloas`) and parameterized by preset. -/
def finalizedCheckpointEpochOffset : Preset → Nat
  | .mainnet => 0x2901c0
  | .minimal => 0x1bc0

/-- Value of `state.finalized_checkpoint.epoch` read from memory at `a`. -/
def finalizedEpoch (p : Preset) (m : Memory) (a : Nat) : Nat :=
  u64At m (a + finalizedCheckpointEpochOffset p)

theorem finalizedEpoch_lt (p : Preset) (m : Memory) (a : Nat) :
    finalizedEpoch p m a < 2 ^ 64 :=
  GetCurrentEpoch.u64At_lt m _

/-- Construct an `EthLib.Consensus.BeaconState` from memory at `a`, populating `slot` from
`a + GetCurrentEpoch.beaconStateSlotOffset` and `finalizedCheckpoint.epoch` from
`a + finalizedCheckpointEpochOffset p`. -/
def stateAt (p : Preset) (m : Memory) (a : Nat) :
    EthLib.Consensus.BeaconState (ComputeEpochAtSlot.toEthLibPreset p) .phase0 :=
  { GetCurrentEpoch.stateAt p m a with
    finalizedCheckpoint := ⟨UInt64.ofNat (finalizedEpoch p m a), Vector.replicate 32 0⟩ }

/-- EthLib reference result for `lantern_get_finality_delay`:
`EthLib.Consensus.getFinalityDelay (stateAt p m a)`. -/
def ref (p : Preset) (m : Memory) (a : Nat) :
    Except EthLib.Consensus.TransitionError Nat :=
  (EthLib.Consensus.getFinalityDelay (stateAt p m a)).map UInt64.toNat

private theorem getPreviousEpoch_stateAt (p : Preset) (m : Memory) (a : Nat) :
    EthLib.Consensus.getPreviousEpoch (stateAt p m a) =
      EthLib.Consensus.getPreviousEpoch (GetCurrentEpoch.stateAt p m a) := by
  unfold EthLib.Consensus.getPreviousEpoch EthLib.Consensus.getCurrentEpoch
  rfl

theorem ref_eq_ok (p : Preset) (m : Memory) (a : Nat)
    (hle : finalizedEpoch p m a ≤ GetPreviousEpoch.ref p m a) :
    ref p m a = .ok (GetPreviousEpoch.ref p m a - finalizedEpoch p m a) := by
  have hfin_lt : finalizedEpoch p m a < 2 ^ 64 := finalizedEpoch_lt p m a
  have hprev_toNat : (EthLib.Consensus.getPreviousEpoch (stateAt p m a)).toNat =
      GetPreviousEpoch.ref p m a := by
    rw [getPreviousEpoch_stateAt]
    rfl
  have hfin_toNat : (stateAt p m a).finalizedCheckpoint.epoch.toNat =
      finalizedEpoch p m a := by
    change (UInt64.ofNat (finalizedEpoch p m a)).toNat = finalizedEpoch p m a
    exact UInt64.toNat_ofNat_of_lt' hfin_lt
  have hle_u64 : (stateAt p m a).finalizedCheckpoint.epoch ≤
      EthLib.Consensus.getPreviousEpoch (stateAt p m a) := by
    rw [UInt64.le_iff_toNat_le, hprev_toNat, hfin_toNat]
    exact hle
  unfold ref EthLib.Consensus.getFinalityDelay EthLib.Consensus.liftAccessor
    EthLib.Consensus.liftArith EthLib.Base.Uint64.subChecked
  simp only [hle_u64, ↓reduceIte, Except.mapError, Except.map, Except.ok.injEq]
  rw [UInt64.toNat_sub_of_le _ _ hle_u64, hprev_toNat, hfin_toNat]

/-- Caller must:
- `state` is an 8-byte aligned, non-wrapping `BeaconState` buffer of at least
  `GetCurrentEpoch.beaconStateMinBytes a.preset` bytes, with
  `state.finalized_checkpoint.epoch ≤ get_previous_epoch(state)`.
- `out` is an 8-byte aligned, non-wrapping 8-byte `u64` output buffer.
- `out` is byte-disjoint from `state`. -/
def entry (m : Memory) (a : Args) : Prop :=
  a.state % 8 = 0 ∧ Fits a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧
  Apart a.out 8 a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) ∧
  finalizedEpoch a.preset m a.state ≤ GetPreviousEpoch.ref a.preset m a.state

/-- Declared readable footprint: the `BeaconState` buffer (`GetCurrentEpoch.beaconStateMinBytes a.preset` bytes). -/
def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) p

/-- Declared writable footprint: the 8-byte `out` buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

/-- Reference behaviour: always returns `LANTERN_OK` (0) and writes `EthLib.Consensus.getFinalityDelay state`
as an 8-byte little-endian `u64` to `out`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  match ref a.preset m a.state with
  | .ok delay => status = Status.OK ∧ HoldsU64 m' a.out delay
  | .error _ => False

theorem result_iff {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hle : finalizedEpoch a.preset m a.state ≤ GetPreviousEpoch.ref a.preset m a.state) :
    result m a status m' ↔
      status = Status.OK ∧
      HoldsU64 m' a.out (GetPreviousEpoch.ref a.preset m a.state - finalizedEpoch a.preset m a.state) := by
  unfold result
  rw [ref_eq_ok _ _ _ hle]

/-- Documented stack bound per ISA (`docs/reference/helpers.md`, including callees). -/
def stackBytes : Isa → Nat
  | .x86_64 => 104
  | .arm64 => 112
  | .riscv64 => 112

/-- Function contract for `lantern_get_finality_delay` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_get_finality_delay"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := ["lantern_get_previous_epoch", "lantern_get_current_epoch",
              "lantern_saturating_sub", "lantern_compute_epoch_at_slot"]
  effects := fun _ _ _ effs => effs = []
  stackBound isa _ _ := stackBytes isa

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' h _ hr
  dsimp only [spec] at hr
  unfold result at hr
  rw [ref_eq_ok _ _ _ h.2.2.2.2.2] at hr
  rw [hr.1]
  decide

end Lantern.Reference.GetFinalityDelay
