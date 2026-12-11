import LanternReference.Common
import LanternReference.ComputeStartSlotAtEpoch
import LanternReference.GetBlockRootAtSlot
import EthLib.Consensus.Accessors

/-!
EthLib-backed reference and ISA-independent contract for `lantern_get_block_root`
(`docs/reference/helpers.md`, `EthLib.Consensus.getBlockRoot`).

Role: L1. Calls `lantern_compute_start_slot_at_epoch` and `lantern_get_block_root_at_slot`
across all 8 forks (`phase0`..`gloas`) and both presets (`mainnet`/`minimal`).
Arguments: `(state, epoch, out)` where `state` points to a `BeaconState` buffer
(preset-dependent fixed size ≥ `beaconStateMinBytes preset`), `epoch` points to an
8-byte `u64`, and `out` points to a 32-byte `Bytes32` output buffer.
Returns `Status.INVALID_OVERFLOW` (`4`) if `epoch * SLOTS_PER_EPOCH` overflows `UInt64`,
`Status.INVALID_BLOCK_ROOT_SLOT` (`2`) if the start slot is outside `(state.slot - SLOTS_PER_HISTORICAL_ROOT, state.slot)`,
or `Status.OK` (`0`) after writing `state.block_roots[start_slot % SLOTS_PER_HISTORICAL_ROOT]` to `out`.
-/
namespace Lantern.Reference.GetBlockRoot

open Lantern.Reference Lantern.Contract Lantern.Models
open Lantern.Reference.GetBlockRootAtSlot
  (beaconStateSlotOffset beaconStateBlockRootsOffset slotsPerHistoricalRoot beaconStateMinBytes
   toEthLibPreset stateAt slotsPerHistoricalRoot_eq)

/-- ABI and preset arguments of `lantern_get_block_root(state, epoch, out)`. -/
structure Args where
  preset : Preset
  state : Nat
  epoch : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Extract the pointer argument list in core ABI order. -/
def argsList (a : Args) : List Nat := [a.state, a.epoch, a.out]

private theorem toEthLibPreset_eq (p : Preset) :
    ComputeStartSlotAtEpoch.toEthLibPreset p = toEthLibPreset p := by
  cases p <;> rfl

private theorem readLE_eq_of_bytes (m₁ m₂ : Memory) (base : Nat) :
    ∀ (w off : Nat),
      (∀ j < w, byteAt m₁ (base + off + j) = byteAt m₂ (base + off + j)) →
      readLE m₁ (base + off) w = readLE m₂ (base + off) w
  | 0, _, _ => rfl
  | w + 1, off, hb => by
    have ih := readLE_eq_of_bytes m₁ m₂ base w (off + 1) (fun j hj => by
      have h1 := hb (j + 1) (by omega)
      rwa [show base + off + (j + 1) = base + (off + 1) + j by omega] at h1)
    have h0 := hb 0 (by omega)
    simp only [Nat.add_zero] at h0
    simp only [readLE, Nat.add_assoc, h0, ih]

private theorem block_bounds (p : Preset) :
    beaconStateBlockRootsOffset + 32 * slotsPerHistoricalRoot p ≤ beaconStateMinBytes p ∧
    beaconStateSlotOffset + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem slotsRoot_ne_zero (p : Preset) :
    (toEthLibPreset p).SLOTS_PER_HISTORICAL_ROOT ≠ 0 := by
  cases p <;> decide

private theorem uint64_ofNat_toNat_eq (n : Nat) (h : n < 2 ^ 64) :
    (UInt64.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

private theorem addChecked_slot_ok (p : Preset) (s : Nat) (hs : s < 2 ^ 64)
    (hsum : s + slotsPerHistoricalRoot p < 2 ^ 64) :
    EthLib.Base.Uint64.addChecked (UInt64.ofNat s)
      (toEthLibPreset p).SLOTS_PER_HISTORICAL_ROOT =
      .ok (UInt64.ofNat s + (toEthLibPreset p).SLOTS_PER_HISTORICAL_ROOT) := by
  have hs_nat : (UInt64.ofNat s).toNat = s := uint64_ofNat_toNat_eq s hs
  have hsum_nat : (UInt64.ofNat s).toNat + (toEthLibPreset p).SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64 := by
    rw [hs_nat, slotsPerHistoricalRoot_eq]; exact hsum
  simp only [EthLib.Base.Uint64.addChecked, hsum_nat, ↓reduceIte]

private theorem addChecked_slot_err (p : Preset) (s : Nat) (hs : s < 2 ^ 64)
    (hOv : 2 ^ 64 ≤ s + slotsPerHistoricalRoot p) :
    EthLib.Base.Uint64.addChecked (UInt64.ofNat s)
      (toEthLibPreset p).SLOTS_PER_HISTORICAL_ROOT = .error .overflow := by
  have hs_nat : (UInt64.ofNat s).toNat = s := uint64_ofNat_toNat_eq s hs
  have hnot : ¬((UInt64.ofNat s).toNat + (toEthLibPreset p).SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64) := by
    rw [hs_nat, slotsPerHistoricalRoot_eq]; omega
  simp only [EthLib.Base.Uint64.addChecked, hnot, ↓reduceIte]

/-- Expected 32-byte block root at `slotVal % SLOTS_PER_HISTORICAL_ROOT`. -/
def blockRootAtSlotBytes (m : Memory) (p : Preset) (stateAddr slotVal : Nat) : ByteArray :=
  ⟨(Vector.ofFn fun b : Fin 32 =>
    byteAt m (stateAddr + beaconStateBlockRootsOffset +
      32 * (slotVal % slotsPerHistoricalRoot p) + b.val)).toArray⟩

theorem blockRootAtSlotBytes_size (m : Memory) (p : Preset) (stateAddr slotVal : Nat) :
    (blockRootAtSlotBytes m p stateAddr slotVal).size = 32 := by
  simp [blockRootAtSlotBytes, ByteArray.size]

theorem blockRootAtSlotBytes_get (m : Memory) (p : Preset) (stateAddr slotVal : Nat) (i : Fin 32) :
    (blockRootAtSlotBytes m p stateAddr slotVal)[i.val]'(by rw [blockRootAtSlotBytes_size]; exact i.isLt) =
      byteAt m (stateAddr + beaconStateBlockRootsOffset +
        32 * (slotVal % slotsPerHistoricalRoot p) + i.val) := by
  change (ByteArray.mk _).get i.val _ = _
  simp [ByteArray.get]

/-- Exact natural-number range condition `slotVal < state.slot ≤ slotVal + SLOTS_PER_HISTORICAL_ROOT`. -/
def inSlotWindow (m : Memory) (p : Preset) (stateAddr slotVal : Nat) : Prop :=
  slotVal < u64At m (stateAddr + beaconStateSlotOffset) ∧
  u64At m (stateAddr + beaconStateSlotOffset) - slotVal ≤ slotsPerHistoricalRoot p

instance (m : Memory) (p : Preset) (stateAddr slotVal : Nat) :
    Decidable (inSlotWindow m p stateAddr slotVal) := by
  unfold inSlotWindow; infer_instance

/-- EthLib reference call: `EthLib.Consensus.getBlockRoot`. -/
def ethLibBlockRoot (m : Memory) (a : Args) :
    Except EthLib.Consensus.AccessorError ByteArray :=
  (EthLib.Consensus.getBlockRoot
    (stateAt a.preset m a.state) (UInt64.ofNat (u64At m a.epoch))).map fun r => ⟨r.toArray⟩

private theorem startSlot_eq_none {p : Preset} {ep : Nat}
    (hnone : ComputeStartSlotAtEpoch.ref p ep = none) :
    EthLib.Consensus.computeStartSlotAtEpoch (toEthLibPreset p) (UInt64.ofNat ep) =
      .error .overflow := by
  unfold ComputeStartSlotAtEpoch.ref at hnone
  rw [toEthLibPreset_eq] at hnone
  unfold EthLib.Consensus.computeStartSlotAtEpoch EthLib.Base.Uint64.mulChecked at hnone ⊢
  by_cases hc : (UInt64.ofNat ep).toNat * (toEthLibPreset p).SLOTS_PER_EPOCH.toNat < 2 ^ 64
  · simp only [hc, ↓reduceIte] at hnone; cases hnone
  · exact ite_eq_right (fun h => absurd h hc)

private theorem startSlot_eq_some {p : Preset} {ep slotVal : Nat}
    (hsome : ComputeStartSlotAtEpoch.ref p ep = some slotVal) :
    EthLib.Consensus.computeStartSlotAtEpoch (toEthLibPreset p) (UInt64.ofNat ep) =
      .ok (UInt64.ofNat slotVal) := by
  unfold ComputeStartSlotAtEpoch.ref at hsome
  rw [toEthLibPreset_eq] at hsome
  cases h : EthLib.Consensus.computeStartSlotAtEpoch (toEthLibPreset p) (UInt64.ofNat ep) with
  | error _ => rw [h] at hsome; cases hsome
  | ok v =>
    rw [h] at hsome
    simp only [Option.some.injEq] at hsome
    subst hsome
    simp [UInt64.ofNat_toNat]

theorem ethLibBlockRoot_eq_startSlot_overflow (m : Memory) (a : Args)
    (hnone : ComputeStartSlotAtEpoch.ref a.preset (u64At m a.epoch) = none) :
    ethLibBlockRoot m a = .error (.arith .overflow) := by
  unfold ethLibBlockRoot EthLib.Consensus.getBlockRoot EthLib.Consensus.liftArith
  rw [startSlot_eq_none hnone]
  rfl

theorem ethLibBlockRoot_eq_ok (m : Memory) (a : Args) {slotVal : Nat}
    (hsome : ComputeStartSlotAtEpoch.ref a.preset (u64At m a.epoch) = some slotVal)
    (hwin : inSlotWindow m a.preset a.state slotVal)
    (hnoOv : slotVal + slotsPerHistoricalRoot a.preset < 2 ^ 64) :
    ethLibBlockRoot m a = .ok (blockRootAtSlotBytes m a.preset a.state slotVal) := by
  have hsl : slotVal < 2 ^ 64 :=
    ComputeStartSlotAtEpoch.ref_lt (ComputeStartSlotAtEpoch.u64At_lt m a.epoch) hsome
  have hst : u64At m (a.state + beaconStateSlotOffset) < 2 ^ 64 :=
    GetBlockRootAtSlot.u64At_lt m (a.state + beaconStateSlotOffset)
  have hs_nat : (UInt64.ofNat slotVal).toNat = slotVal := uint64_ofNat_toNat_eq _ hsl
  have hst_nat : (UInt64.ofNat (u64At m (a.state + beaconStateSlotOffset))).toNat =
      u64At m (a.state + beaconStateSlotOffset) := uint64_ofNat_toNat_eq _ hst
  have hlt_u : UInt64.ofNat slotVal < UInt64.ofNat (u64At m (a.state + beaconStateSlotOffset)) := by
    rw [UInt64.lt_iff_toNat_lt, hs_nat, hst_nat]
    exact hwin.1
  have hsum_nat : (UInt64.ofNat slotVal +
      (toEthLibPreset a.preset).SLOTS_PER_HISTORICAL_ROOT).toNat =
      slotVal + slotsPerHistoricalRoot a.preset := by
    rw [UInt64.toNat_add, hs_nat, slotsPerHistoricalRoot_eq, Nat.mod_eq_of_lt hnoOv]
  have hle_u : UInt64.ofNat (u64At m (a.state + beaconStateSlotOffset)) ≤
      UInt64.ofNat slotVal + (toEthLibPreset a.preset).SLOTS_PER_HISTORICAL_ROOT := by
    rw [UInt64.le_iff_toNat_le, hst_nat, hsum_nat]
    have := hwin.2
    omega
  have hadd := addChecked_slot_ok a.preset slotVal hsl hnoOv
  have hmod :
      ((UInt64.ofNat slotVal % (toEthLibPreset a.preset).SLOTS_PER_HISTORICAL_ROOT).toNat) =
        slotVal % slotsPerHistoricalRoot a.preset := by
    rw [UInt64.toNat_mod, hs_nat, slotsPerHistoricalRoot_eq]
  unfold ethLibBlockRoot EthLib.Consensus.getBlockRoot EthLib.Consensus.getBlockRootAtSlot
    EthLib.Consensus.liftArith EthLib.Consensus.readCircular
  rw [startSlot_eq_some hsome]
  simp only [stateAt, hlt_u, hadd, hle_u, ↓reduceIte, bind, Except.bind,
    Except.mapError, Except.map]
  rw [dite_eq_right (slotsRoot_ne_zero a.preset)]
  dsimp only [EthLib.Serialization.Ssz.RootedVector.ofVector]
  simp [hmod, blockRootAtSlotBytes]

theorem ethLibBlockRoot_eq_outOfRange (m : Memory) (a : Args) {slotVal : Nat}
    (hsome : ComputeStartSlotAtEpoch.ref a.preset (u64At m a.epoch) = some slotVal)
    (hout : ¬inSlotWindow m a.preset a.state slotVal) :
    ∃ s1 s2, ethLibBlockRoot m a = .error (.slotOutOfRange s1 s2) := by
  have hsl : slotVal < 2 ^ 64 :=
    ComputeStartSlotAtEpoch.ref_lt (ComputeStartSlotAtEpoch.u64At_lt m a.epoch) hsome
  have hst : u64At m (a.state + beaconStateSlotOffset) < 2 ^ 64 :=
    GetBlockRootAtSlot.u64At_lt m (a.state + beaconStateSlotOffset)
  have hs_nat : (UInt64.ofNat slotVal).toNat = slotVal := uint64_ofNat_toNat_eq _ hsl
  have hst_nat : (UInt64.ofNat (u64At m (a.state + beaconStateSlotOffset))).toNat =
      u64At m (a.state + beaconStateSlotOffset) := uint64_ofNat_toNat_eq _ hst
  by_cases hlt : slotVal < u64At m (a.state + beaconStateSlotOffset)
  · have hgt : slotsPerHistoricalRoot a.preset < u64At m (a.state + beaconStateSlotOffset) - slotVal := by
      unfold inSlotWindow at hout; omega
    have hnoOv : slotVal + slotsPerHistoricalRoot a.preset < 2 ^ 64 := by omega
    have hlt_u : UInt64.ofNat slotVal < UInt64.ofNat (u64At m (a.state + beaconStateSlotOffset)) := by
      rw [UInt64.lt_iff_toNat_lt, hs_nat, hst_nat]; exact hlt
    have hsum_nat : (UInt64.ofNat slotVal +
        (toEthLibPreset a.preset).SLOTS_PER_HISTORICAL_ROOT).toNat =
        slotVal + slotsPerHistoricalRoot a.preset := by
      rw [UInt64.toNat_add, hs_nat, slotsPerHistoricalRoot_eq, Nat.mod_eq_of_lt hnoOv]
    have hnle_u : ¬(UInt64.ofNat (u64At m (a.state + beaconStateSlotOffset)) ≤
        UInt64.ofNat slotVal + (toEthLibPreset a.preset).SLOTS_PER_HISTORICAL_ROOT) := by
      rw [UInt64.le_iff_toNat_le, hst_nat, hsum_nat]; omega
    have hadd := addChecked_slot_ok a.preset slotVal hsl hnoOv
    unfold ethLibBlockRoot EthLib.Consensus.getBlockRoot EthLib.Consensus.getBlockRootAtSlot
      EthLib.Consensus.liftArith
    rw [startSlot_eq_some hsome]
    simp only [stateAt, hlt_u, hadd, hnle_u, ↓reduceIte, bind, Except.bind,
      Except.mapError, Except.map, throw]
    exact ⟨_, _, rfl⟩
  · have hnlt_u : ¬(UInt64.ofNat slotVal < UInt64.ofNat (u64At m (a.state + beaconStateSlotOffset))) := by
      rw [UInt64.lt_iff_toNat_lt, hs_nat, hst_nat]; exact hlt
    unfold ethLibBlockRoot EthLib.Consensus.getBlockRoot EthLib.Consensus.getBlockRootAtSlot
      EthLib.Consensus.liftArith
    rw [startSlot_eq_some hsome]
    simp only [stateAt, hnlt_u, ↓reduceIte, bind, Except.bind,
      Except.mapError, Except.map, throw]
    exact ⟨_, _, rfl⟩

theorem ethLibBlockRoot_eq_slot_overflow (m : Memory) (a : Args) {slotVal : Nat}
    (hsome : ComputeStartSlotAtEpoch.ref a.preset (u64At m a.epoch) = some slotVal)
    (hwin : inSlotWindow m a.preset a.state slotVal)
    (hOv : 2 ^ 64 ≤ slotVal + slotsPerHistoricalRoot a.preset) :
    ethLibBlockRoot m a = .error (.arith .overflow) := by
  have hsl : slotVal < 2 ^ 64 :=
    ComputeStartSlotAtEpoch.ref_lt (ComputeStartSlotAtEpoch.u64At_lt m a.epoch) hsome
  have hst : u64At m (a.state + beaconStateSlotOffset) < 2 ^ 64 :=
    GetBlockRootAtSlot.u64At_lt m (a.state + beaconStateSlotOffset)
  have hs_nat : (UInt64.ofNat slotVal).toNat = slotVal := uint64_ofNat_toNat_eq _ hsl
  have hst_nat : (UInt64.ofNat (u64At m (a.state + beaconStateSlotOffset))).toNat =
      u64At m (a.state + beaconStateSlotOffset) := uint64_ofNat_toNat_eq _ hst
  have hlt_u : UInt64.ofNat slotVal < UInt64.ofNat (u64At m (a.state + beaconStateSlotOffset)) := by
    rw [UInt64.lt_iff_toNat_lt, hs_nat, hst_nat]; exact hwin.1
  have hadd := addChecked_slot_err a.preset slotVal hsl hOv
  unfold ethLibBlockRoot EthLib.Consensus.getBlockRoot EthLib.Consensus.getBlockRootAtSlot
    EthLib.Consensus.liftArith
  rw [startSlot_eq_some hsome]
  simp only [stateAt, hlt_u, hadd, ↓reduceIte, bind, Except.bind, Except.mapError, Except.map]

/-- Caller must:
- `state` is an 8-byte aligned, non-wrapping `BeaconState` buffer of at least
  `beaconStateMinBytes a.preset` bytes.
- `epoch` is an 8-byte aligned, non-wrapping 8-byte `u64` buffer.
- `out` is an 8-byte aligned, non-wrapping 32-byte `Bytes32` output buffer.
- `out` is byte-disjoint from `state` and `epoch`. -/
def entry (_m : Memory) (a : Args) : Prop :=
  a.state % 8 = 0 ∧ Fits a.state (beaconStateMinBytes a.preset) ∧
  a.epoch % 8 = 0 ∧ Fits a.epoch 8 ∧
  a.out % 8 = 0 ∧ Fits a.out 32 ∧
  Apart a.out 32 a.state (beaconStateMinBytes a.preset) ∧
  Apart a.out 32 a.epoch 8

/-- Declared readable footprint: the `state` fixed prefix and `epoch` input buffer. -/
def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state (beaconStateMinBytes a.preset) p ∨ Within a.epoch 8 p

/-- Declared writable footprint: the 32-byte `out` buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 32 p

/-- Reference behaviour backed by `EthLib.Consensus.getBlockRoot`:
returns `LANTERN_INVALID_OVERFLOW` (`4`) leaving `out` unchanged if `epoch * SLOTS_PER_EPOCH`
overflows `u64`; otherwise delegates to `lantern_get_block_root_at_slot(state, startSlot, out)`
returning `LANTERN_OK` (`0`) and writing `block_roots[startSlot % SLOTS_PER_HISTORICAL_ROOT]`
to `out` when `startSlot < state.slot ≤ startSlot + SLOTS_PER_HISTORICAL_ROOT` (noting that when
`startSlot < state.slot` and `2^64 ≤ startSlot + SLOTS_PER_HISTORICAL_ROOT`, `state.slot < 2^64 ≤
startSlot + SLOTS_PER_HISTORICAL_ROOT` holds in `ℕ` while `EthLib` reports `addChecked` overflow),
or `LANTERN_INVALID_BLOCK_ROOT_SLOT` (`2`) leaving `out` unchanged otherwise. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  match ComputeStartSlotAtEpoch.ref a.preset (u64At m a.epoch) with
  | none =>
      status = Status.INVALID_OVERFLOW ∧ SameBytes m m' a.out 32
  | some slotVal =>
      match ethLibBlockRoot m a with
      | .ok root => status = Status.OK ∧ HoldsBytes m' a.out root
      | .error (.slotOutOfRange _ _) =>
          status = Status.INVALID_BLOCK_ROOT_SLOT ∧ SameBytes m m' a.out 32
      | .error (.arith .overflow) =>
          status = Status.OK ∧ HoldsBytes m' a.out (blockRootAtSlotBytes m a.preset a.state slotVal)
      | .error _ => False

theorem result_overflow_iff (m : Memory) (a : Args) (status : Nat) (m' : Memory)
    (hnone : ComputeStartSlotAtEpoch.ref a.preset (u64At m a.epoch) = none) :
    result m a status m' ↔ status = Status.INVALID_OVERFLOW ∧ SameBytes m m' a.out 32 := by
  unfold result
  rw [hnone]

theorem result_ok_iff (m : Memory) (a : Args) (status : Nat) (m' : Memory) {slotVal : Nat}
    (hsome : ComputeStartSlotAtEpoch.ref a.preset (u64At m a.epoch) = some slotVal)
    (hwin : inSlotWindow m a.preset a.state slotVal) :
    result m a status m' ↔
      status = Status.OK ∧ HoldsBytes m' a.out (blockRootAtSlotBytes m a.preset a.state slotVal) := by
  unfold result
  rw [hsome]
  by_cases hnoOv : slotVal + slotsPerHistoricalRoot a.preset < 2 ^ 64
  · rw [ethLibBlockRoot_eq_ok m a hsome hwin hnoOv]
  · rw [ethLibBlockRoot_eq_slot_overflow m a hsome hwin (by omega)]

theorem result_slot_err_iff (m : Memory) (a : Args) (status : Nat) (m' : Memory) {slotVal : Nat}
    (hsome : ComputeStartSlotAtEpoch.ref a.preset (u64At m a.epoch) = some slotVal)
    (hout : ¬inSlotWindow m a.preset a.state slotVal) :
    result m a status m' ↔
      status = Status.INVALID_BLOCK_ROOT_SLOT ∧ SameBytes m m' a.out 32 := by
  unfold result
  rw [hsome]
  obtain ⟨s1, s2, hs⟩ := ethLibBlockRoot_eq_outOfRange m a hsome hout
  rw [hs]

/-- Bridge a `GetBlockRootAtSlot.result` post-state (on memory `mSlot` agreeing with `m` on `state` and
`out`, and holding `slotVal` at `slotAddr`) directly to `GetBlockRoot.result m a status m'`. -/
theorem result_of_getBlockRootAtSlot (m mSlot m' : Memory) (a : Args)
    (slotAddr slotVal status : Nat)
    (hsome : ComputeStartSlotAtEpoch.ref a.preset (u64At m a.epoch) = some slotVal)
    (hslot : u64At mSlot slotAddr = slotVal)
    (hstate : ∀ p, Within a.state (beaconStateMinBytes a.preset) p → mSlot p = m p)
    (hout : ∀ p, Within a.out 32 p → mSlot p = m p)
    (hfitS : Fits a.state (beaconStateMinBytes a.preset))
    (hfitO : Fits a.out 32)
    (hres : GetBlockRootAtSlot.result mSlot ⟨a.preset, a.state, slotAddr, a.out⟩ status m') :
    result m a status m' := by
  have hb := block_bounds a.preset
  have hslotEq : u64At mSlot (a.state + beaconStateSlotOffset) =
      u64At m (a.state + beaconStateSlotOffset) := by
    unfold u64At
    apply readLE_eq_of_bytes mSlot m a.state 8 beaconStateSlotOffset
    intro j hj
    have hlt : a.state + beaconStateSlotOffset + j < 2 ^ 64 := by unfold Fits at hfitS; omega
    have hwithin : Within a.state (beaconStateMinBytes a.preset)
        (addr (a.state + beaconStateSlotOffset + j)) := by
      unfold Within Lantern.Reference.addr
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      omega
    unfold byteAt
    rw [hstate _ hwithin]
  have hwinIff : GetBlockRootAtSlot.inWindow mSlot ⟨a.preset, a.state, slotAddr, a.out⟩ ↔
      inSlotWindow m a.preset a.state slotVal := by
    simp only [GetBlockRootAtSlot.inWindow, inSlotWindow, hslot, hslotEq]
  by_cases hwin : inSlotWindow m a.preset a.state slotVal
  · have hwin' : GetBlockRootAtSlot.inWindow mSlot ⟨a.preset, a.state, slotAddr, a.out⟩ :=
      hwinIff.mpr hwin
    rw [GetBlockRootAtSlot.result_ok_iff mSlot ⟨a.preset, a.state, slotAddr, a.out⟩ status m' hwin'] at hres
    rw [result_ok_iff m a status m' hsome hwin]
    refine ⟨hres.1, ?_⟩
    have hbrEq : GetBlockRootAtSlot.blockRootBytes mSlot ⟨a.preset, a.state, slotAddr, a.out⟩ =
        blockRootAtSlotBytes m a.preset a.state slotVal := by
      apply ByteArray.ext
      apply Array.ext_iff.mpr
      refine ⟨by simp [GetBlockRootAtSlot.blockRootBytes, blockRootAtSlotBytes], fun i hi1 hi2 => ?_⟩
      simp only [GetBlockRootAtSlot.blockRootBytes, blockRootAtSlotBytes, Vector.getElem_toArray,
        Vector.getElem_ofFn, hslot]
      have hidx_lt : slotVal % slotsPerHistoricalRoot a.preset < slotsPerHistoricalRoot a.preset := by
        apply Nat.mod_lt; cases a.preset <;> decide
      have hlt : a.state + beaconStateBlockRootsOffset +
          32 * (slotVal % slotsPerHistoricalRoot a.preset) + i < 2 ^ 64 := by
        unfold Fits at hfitS
        have hi32 : i < 32 := by
          simpa [GetBlockRootAtSlot.blockRootBytes] using hi1
        omega
      have hwithin : Within a.state (beaconStateMinBytes a.preset)
          (addr (a.state + beaconStateBlockRootsOffset +
            32 * (slotVal % slotsPerHistoricalRoot a.preset) + i)) := by
        unfold Within Lantern.Reference.addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        have hi32 : i < 32 := by
          simpa [GetBlockRootAtSlot.blockRootBytes] using hi1
        omega
      unfold byteAt
      rw [hstate _ hwithin]
    simpa [hbrEq] using hres.2
  · have hout' : ¬GetBlockRootAtSlot.inWindow mSlot ⟨a.preset, a.state, slotAddr, a.out⟩ :=
      fun h => hwin (hwinIff.mp h)
    rw [GetBlockRootAtSlot.result_err_iff mSlot ⟨a.preset, a.state, slotAddr, a.out⟩ status m' hout'] at hres
    rw [result_slot_err_iff m a status m' hsome hwin]
    refine ⟨hres.1, ?_⟩
    intro j hj
    have hw : Within a.out 32 (addr (a.out + j)) := by
      have hlt : a.out + j < 2 ^ 64 := by unfold Fits at hfitO; omega
      unfold Within Lantern.Reference.addr
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      omega
    exact (hres.2 j hj).trans (hout _ hw)

/-- Documented stack bound per ISA (`48` own bytes plus max callee stack `8`/`0`/`0`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 56
  | .arm64 => 48
  | .riscv64 => 48

/-- Function contract for `lantern_get_block_root` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_get_block_root"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := ["lantern_compute_start_slot_at_epoch", "lantern_get_block_root_at_slot"]
  stackBound isa _ _ := stackBytes isa

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ h
  dsimp only [spec] at h
  cases href : ComputeStartSlotAtEpoch.ref a.preset (u64At m a.epoch) with
  | none =>
    rw [result_overflow_iff m a s m' href] at h
    rw [h.1]; decide
  | some slotVal =>
    by_cases hwin : inSlotWindow m a.preset a.state slotVal
    · rw [result_ok_iff m a s m' href hwin] at h
      rw [h.1]; decide
    · rw [result_slot_err_iff m a s m' href hwin] at h
      rw [h.1]; decide

end Lantern.Reference.GetBlockRoot
