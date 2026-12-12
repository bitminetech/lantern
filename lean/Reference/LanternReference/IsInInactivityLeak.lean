import LanternReference.Common
import LanternReference.GetCurrentEpoch
import LanternReference.GetPreviousEpoch
import LanternReference.GetFinalityDelay
import EthLib.Consensus.Transition.EpochRewards

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_is_in_inactivity_leak` (`docs/reference/helpers.md`,
`EthLib.Consensus.isInInactivityLeak`).

Role: L1. Calls `lantern_get_finality_delay` across all 8 forks (`phase0`..`gloas`)
and both presets (`mainnet`/`minimal`). Status `LANTERN_OK` (0) always.
Arguments: `(state, out)` where `state` points to a `BeaconState` buffer
(preset-dependent fixed size ≥ `GetCurrentEpoch.beaconStateMinBytes preset`) and `out`
points to an 8-byte `u64` boolean output buffer (`0` or `1`).
-/
namespace Lantern.Reference.IsInInactivityLeak

open Lantern.Reference Lantern.Contract Lantern.Models

/-- ABI and preset arguments of `lantern_is_in_inactivity_leak(state, out)`. -/
structure Args where
  preset : Preset
  state : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Extract the pointer argument list in core ABI order. -/
def argsList (a : Args) : List Nat := [a.state, a.out]

/-- Map caller arguments to callee `lantern_get_finality_delay(state, delayOut)`. -/
def toDelayArgs (a : Args) (delayOut : Nat) : GetFinalityDelay.Args :=
  ⟨a.preset, a.state, delayOut⟩

/-- `MIN_EPOCHS_TO_INACTIVITY_PENALTY` from `EthLib` preset (`4` on both `mainnet` and `minimal`). -/
def minEpochsToInactivityPenalty (p : Preset) : Nat :=
  (ComputeEpochAtSlot.toEthLibPreset p).MIN_EPOCHS_TO_INACTIVITY_PENALTY.toNat

theorem minEpochsToInactivityPenalty_eq (p : Preset) :
    minEpochsToInactivityPenalty p = 4 := by
  cases p <;> rfl

/-- EthLib reference result for `lantern_is_in_inactivity_leak`:
`EthLib.Consensus.isInInactivityLeak (GetFinalityDelay.stateAt p m a)`. -/
def ref (p : Preset) (m : Memory) (a : Nat) :
    Except EthLib.Consensus.TransitionError Bool :=
  EthLib.Consensus.isInInactivityLeak (GetFinalityDelay.stateAt p m a)

theorem ref_eq_ok (p : Preset) (m : Memory) (a : Nat)
    (hle : GetFinalityDelay.finalizedEpoch p m a ≤ GetPreviousEpoch.ref p m a) :
    ref p m a = .ok (decide (4 < GetPreviousEpoch.ref p m a - GetFinalityDelay.finalizedEpoch p m a)) := by
  have hdelay : GetFinalityDelay.ref p m a =
      .ok (GetPreviousEpoch.ref p m a - GetFinalityDelay.finalizedEpoch p m a) :=
    GetFinalityDelay.ref_eq_ok p m a hle
  unfold GetFinalityDelay.ref at hdelay
  cases hgf : EthLib.Consensus.getFinalityDelay (GetFinalityDelay.stateAt p m a) with
  | error e =>
    simp only [hgf, Except.map] at hdelay
    cases hdelay
  | ok d =>
    simp only [hgf, Except.map, Except.ok.injEq] at hdelay
    unfold ref EthLib.Consensus.isInInactivityLeak
    rw [hgf]
    have hmin : (ComputeEpochAtSlot.toEthLibPreset p).MIN_EPOCHS_TO_INACTIVITY_PENALTY = (4 : UInt64) := by
      cases p <;> rfl
    change Except.ok (decide ((ComputeEpochAtSlot.toEthLibPreset p).MIN_EPOCHS_TO_INACTIVITY_PENALTY < d)) = _
    simp [hmin, UInt64.lt_iff_toNat_lt, hdelay]

/-- Caller must:
- `state` is an 8-byte aligned, non-wrapping `BeaconState` buffer of at least
  `GetCurrentEpoch.beaconStateMinBytes a.preset` bytes, with
  `state.finalized_checkpoint.epoch ≤ get_previous_epoch(state)`.
- `out` is an 8-byte aligned, non-wrapping 8-byte `u64` boolean output buffer.
- `out` is byte-disjoint from `state`. -/
def entry (m : Memory) (a : Args) : Prop :=
  a.state % 8 = 0 ∧ Fits a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧
  Apart a.out 8 a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) ∧
  GetFinalityDelay.finalizedEpoch a.preset m a.state ≤ GetPreviousEpoch.ref a.preset m a.state

/-- Declared readable footprint: the `BeaconState` buffer (`GetCurrentEpoch.beaconStateMinBytes a.preset` bytes). -/
def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) p

/-- Declared writable footprint: the 8-byte `out` buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

/-- Reference behaviour: always returns `LANTERN_OK` (0) and writes `1` if `isInInactivityLeak` is true
and `0` otherwise as an 8-byte little-endian `u64` to `out`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  match ref a.preset m a.state with
  | .ok leak => status = Status.OK ∧ HoldsU64 m' a.out (if leak then 1 else 0)
  | .error _ => False

theorem result_iff {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hle : GetFinalityDelay.finalizedEpoch a.preset m a.state ≤ GetPreviousEpoch.ref a.preset m a.state) :
    result m a status m' ↔
      status = Status.OK ∧
      HoldsU64 m' a.out
        (if 4 < GetPreviousEpoch.ref a.preset m a.state - GetFinalityDelay.finalizedEpoch a.preset m a.state
         then 1 else 0) := by
  unfold result
  rw [ref_eq_ok _ _ _ hle]
  simp only [decide_eq_true_eq]

/-- Documented stack bound per ISA (`docs/reference/helpers.md`, caller frame + `lantern_get_finality_delay`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 136
  | .arm64 => 144
  | .riscv64 => 144

/-- Function contract for `lantern_is_in_inactivity_leak` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_is_in_inactivity_leak"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := ["lantern_get_finality_delay", "lantern_get_previous_epoch", "lantern_get_current_epoch",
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

end Lantern.Reference.IsInInactivityLeak
