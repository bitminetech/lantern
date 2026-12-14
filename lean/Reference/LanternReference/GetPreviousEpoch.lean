import LanternReference.Common
import LanternReference.GetCurrentEpoch
import LanternReference.SaturatingSub
import EthLib.Consensus.Accessors

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_get_previous_epoch` (`docs/reference/helpers.md`,
`EthLib.Consensus.getPreviousEpoch`).

Role: L1. Calls `lantern_get_current_epoch` and `lantern_saturating_sub` across all 8 forks
(`phase0`..`gloas`) and both presets (`mainnet`/`minimal`). Status `LANTERN_OK` (0) always.
Arguments: `(state, out)` where `state` points to a `BeaconState` buffer
(preset-dependent fixed size ≥ `GetCurrentEpoch.beaconStateMinBytes preset`) and `out` points to an
8-byte `u64` output buffer.
-/
namespace Lantern.Reference.GetPreviousEpoch

open Lantern.Reference Lantern.Contract Lantern.Models

/-- ABI and preset arguments of `lantern_get_previous_epoch(state, out)`. -/
structure Args where
  preset : Preset
  state : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Extract the pointer argument list in core ABI order. -/
def argsList (a : Args) : List Nat := [a.state, a.out]

/-- EthLib reference value for `lantern_get_previous_epoch`:
`EthLib.Consensus.getPreviousEpoch (GetCurrentEpoch.stateAt p m a)`. -/
def ref (p : Preset) (m : Memory) (a : Nat) : Nat :=
  (EthLib.Consensus.getPreviousEpoch (GetCurrentEpoch.stateAt p m a)).toNat

theorem ref_eq_saturatingSub (p : Preset) (m : Memory) (a : Nat) :
    ref p m a =
      (SaturatingSub.saturatingSub
        (UInt64.ofNat (GetCurrentEpoch.ref p m a))
        (UInt64.ofNat 1)).toNat := by
  unfold ref GetCurrentEpoch.ref EthLib.Consensus.getPreviousEpoch SaturatingSub.saturatingSub
  rw [UInt64.ofNat_toNat]
  rfl

theorem ref_eq_sub (p : Preset) (m : Memory) (a : Nat) :
    ref p m a = GetCurrentEpoch.ref p m a - 1 := by
  rw [ref_eq_saturatingSub, SaturatingSub.saturatingSub_toNat, UInt64.toNat_ofNat',
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt (GetCurrentEpoch.ref_lt p m a),
    Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64)]

theorem ref_lt (p : Preset) (m : Memory) (a : Nat) :
    ref p m a < 2 ^ 64 := by
  rw [ref_eq_sub]
  have := GetCurrentEpoch.ref_lt p m a
  omega

/-- Caller must:
- `state` is an 8-byte aligned, non-wrapping `BeaconState` buffer of at least
  `GetCurrentEpoch.beaconStateMinBytes a.preset` bytes.
- `out` is an 8-byte aligned, non-wrapping 8-byte `u64` output buffer.
- `out` is byte-disjoint from `state`. -/
def entry (_m : Memory) (a : Args) : Prop :=
  a.state % 8 = 0 ∧ Fits a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧
  Apart a.out 8 a.state (GetCurrentEpoch.beaconStateMinBytes a.preset)

/-- Declared readable footprint: the `BeaconState` buffer (`GetCurrentEpoch.beaconStateMinBytes a.preset` bytes). -/
def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) p

/-- Declared writable footprint: the 8-byte `out` buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

/-- Reference behaviour: always returns `LANTERN_OK` (0) and writes `EthLib.Consensus.getPreviousEpoch state`
as an 8-byte little-endian `u64` to `out`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref a.preset m a.state)

/-- Documented stack bound per ISA (`docs/reference/helpers.md`, including callees). -/
def stackBytes : Isa → Nat
  | .x86_64 => 56
  | .arm64 => 64
  | .riscv64 => 64

/-- Function contract for `lantern_get_previous_epoch` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_get_previous_epoch"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := ["lantern_get_current_epoch", "lantern_saturating_sub", "lantern_compute_epoch_at_slot"]
  effects := fun _ _ _ effs => effs = []
  stackBound isa _ _ := stackBytes isa

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ h
  rw [h.1]
  decide

end Lantern.Reference.GetPreviousEpoch
