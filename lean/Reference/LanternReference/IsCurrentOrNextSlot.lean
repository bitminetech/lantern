import EthLib.Consensus.Gossip.Bid
import LanternReference.Common
import LanternReference.IsWithinSlotRange

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_is_current_or_next_slot` (`docs/reference/networking.md`, `Role: L1`, `gloas`).

Returns `1` when `is_current_slot` holds for `slot` or for `slot - 1`
(`lantern_is_within_slot_range` with `slot_range = 0`), else `0`, using
`EthLib.Consensus.Store.isCurrentOrNextSlot`.
-/
namespace Lantern.Reference.IsCurrentOrNextSlot

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- ABI arguments for `lantern_is_current_or_next_slot(store, slot, current_time_ms)`. -/
structure Args where
  store : Nat
  slot : Nat
  current_time_ms : Nat
  deriving DecidableEq, Repr

/-- Core ABI argument values in register order (`store`, `slot`, `current_time_ms`). -/
def argsList (a : Args) : List Nat :=
  [a.store, a.slot, a.current_time_ms]

/-- Callee arguments for the current-slot check `is_within_slot_range(store, slot, 0, current_time_ms)`. -/
def toCurrArgs (a : Args) : IsWithinSlotRange.Args :=
  ⟨a.store, a.slot, 0, a.current_time_ms⟩

/-- Callee arguments for the previous-slot check `is_within_slot_range(store, slot - 1, 0, current_time_ms)`. -/
def toPrevArgs (a : Args) : IsWithinSlotRange.Args :=
  ⟨a.store, a.slot - 1, 0, a.current_time_ms⟩

/-- EthLib reference result for `lantern_is_current_or_next_slot`. -/
def ref (m : Memory) (a : Args) : Except EthLib.Consensus.ForkChoiceError Bool :=
  EthLib.Consensus.Store.isCurrentOrNextSlot
    (IsWithinSlotRange.configAt m (toCurrArgs a))
    (IsWithinSlotRange.storeAt m (toCurrArgs a))
    (UInt64.ofNat a.slot)
    (UInt64.ofNat a.current_time_ms)

/-- Natural-number semantics of `lantern_is_current_or_next_slot`:
`isWithinSlotRangeNat` holds for `slot` (with range `0`) or for `slot - 1` (with range `0`). -/
def isCurrentOrNextSlotNat (m : Memory) (a : Args) : Bool :=
  IsWithinSlotRange.isWithinSlotRangeNat m (toCurrArgs a) ||
  IsWithinSlotRange.isWithinSlotRangeNat m (toPrevArgs a)

private theorem zero_lt_2_64 : (0 : Nat) < 2 ^ 64 := by decide

private theorem subChecked_one_ok {slot : Nat} (hpos : 0 < slot) (hlt : slot < 2 ^ 64) :
    EthLib.Base.Uint64.subChecked (UInt64.ofNat slot) 1 = .ok (UInt64.ofNat (slot - 1)) := by
  unfold EthLib.Base.Uint64.subChecked
  have hs : (UInt64.ofNat slot).toNat = slot := UInt64.toNat_ofNat_of_lt' hlt
  have hle : (1 : UInt64) ≤ UInt64.ofNat slot := by
    change (1 : UInt64).toNat ≤ (UInt64.ofNat slot).toNat
    rw [hs, show (1 : UInt64).toNat = 1 from rfl]
    omega
  simp only [hle, ↓reduceIte, Except.ok.injEq]
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have hbv : (1 : BitVec 64) ≤ (UInt64.ofNat slot).toBitVec := hle
  change ((UInt64.ofNat slot).toBitVec - (1 : BitVec 64)).toNat = (UInt64.ofNat (slot - 1)).toBitVec.toNat
  rw [BitVec.toNat_sub_of_le hbv]
  have hs' : (UInt64.ofNat slot).toBitVec.toNat = slot := hs
  rw [hs', show (1 : BitVec 64).toNat = 1 from rfl]
  have hlt1 : slot - 1 < 2 ^ 64 := by omega
  exact (UInt64.toNat_ofNat_of_lt' hlt1).symm

/-- Whenever `EthLib.Consensus.Store.isCurrentOrNextSlot` succeeds with `b` and `0 < a.slot`,
`b = isCurrentOrNextSlotNat m a`. -/
theorem ref_eq_when_ok {m : Memory} {a : Args}
    (hpos : 0 < a.slot) (hslot : a.slot < 2 ^ 64) (hcur : a.current_time_ms < 2 ^ 64)
    {b : Bool} (hok : ref m a = .ok b) :
    b = isCurrentOrNextSlotNat m a := by
  have hcfg : IsWithinSlotRange.configAt m (toPrevArgs a) = IsWithinSlotRange.configAt m (toCurrArgs a) := rfl
  have hst : IsWithinSlotRange.storeAt m (toPrevArgs a) = IsWithinSlotRange.storeAt m (toCurrArgs a) := rfl
  have hzero : (0 : UInt64) = UInt64.ofNat 0 := rfl
  unfold ref EthLib.Consensus.Store.isCurrentOrNextSlot EthLib.Consensus.Store.isCurrentSlot at hok
  cases h1 : IsWithinSlotRange.ref m (toCurrArgs a) with
  | error e =>
    have h1' : EthLib.Consensus.Store.isWithinSlotRange (IsWithinSlotRange.configAt m (toCurrArgs a))
        (IsWithinSlotRange.storeAt m (toCurrArgs a)) (UInt64.ofNat a.slot) 0
        (UInt64.ofNat a.current_time_ms) = .error e := h1
    simp [h1', bind, Except.bind] at hok
  | ok cur =>
    have hcur_nat : cur = IsWithinSlotRange.isWithinSlotRangeNat m (toCurrArgs a) :=
      IsWithinSlotRange.ref_eq_when_ok hslot zero_lt_2_64 hcur h1
    have h1' : EthLib.Consensus.Store.isWithinSlotRange (IsWithinSlotRange.configAt m (toCurrArgs a))
        (IsWithinSlotRange.storeAt m (toCurrArgs a)) (UInt64.ofNat a.slot) 0
        (UInt64.ofNat a.current_time_ms) = .ok cur := h1
    have hsub := subChecked_one_ok hpos hslot
    simp only [h1', bind, Except.bind, hsub, Except.mapError] at hok
    cases h2 : IsWithinSlotRange.ref m (toPrevArgs a) with
    | error e =>
      have h2' : EthLib.Consensus.Store.isWithinSlotRange (IsWithinSlotRange.configAt m (toCurrArgs a))
          (IsWithinSlotRange.storeAt m (toCurrArgs a)) (UInt64.ofNat (a.slot - 1)) 0
          (UInt64.ofNat a.current_time_ms) = .error e := by
        rw [hzero, ← hcfg, ← hst]; exact h2
      simp [h2'] at hok
    | ok prev =>
      have hprev_nat : prev = IsWithinSlotRange.isWithinSlotRangeNat m (toPrevArgs a) :=
        IsWithinSlotRange.ref_eq_when_ok (show (toPrevArgs a).slot < 2 ^ 64 by change a.slot - 1 < 2 ^ 64; omega)
          zero_lt_2_64 hcur h2
      have h2' : EthLib.Consensus.Store.isWithinSlotRange (IsWithinSlotRange.configAt m (toCurrArgs a))
          (IsWithinSlotRange.storeAt m (toCurrArgs a)) (UInt64.ofNat (a.slot - 1)) 0
          (UInt64.ofNat a.current_time_ms) = .ok prev := by
        rw [hzero, ← hcfg, ← hst]; exact h2
      simp only [h2', pure, Except.pure, Except.ok.injEq] at hok
      subst hok
      rw [hcur_nat, hprev_nat]
      rfl

/-- When neither `current_time_ms + disparity`, `slot + 1`, nor
`genesis_time_ms + (slot + 1) * SLOT_DURATION_MS + disparity` overflows `2^64`,
`0 < a.slot`, and `SLOT_DURATION_MS ≠ 0`, `EthLib.Consensus.Store.isCurrentOrNextSlot` returns
`.ok (isCurrentOrNextSlotNat m a)`. -/
theorem ref_eq_ok {m : Memory} {a : Args}
    (hpos : 0 < a.slot) (hslot : a.slot < 2 ^ 64) (hcur : a.current_time_ms < 2 ^ 64)
    (hdur : 0 < IsWithinSlotRange.slotDurationMs m (toCurrArgs a))
    (hclock : a.current_time_ms + IsWithinSlotRange.disparity m (toCurrArgs a) < 2 ^ 64)
    (hafter : a.slot + 1 < 2 ^ 64)
    (hend : IsWithinSlotRange.genesisTimeMs m (toCurrArgs a) +
      (a.slot + 1) * IsWithinSlotRange.slotDurationMs m (toCurrArgs a) +
      IsWithinSlotRange.disparity m (toCurrArgs a) < 2 ^ 64) :
    ref m a = .ok (isCurrentOrNextSlotNat m a) := by
  have hc_ok : IsWithinSlotRange.ref m (toCurrArgs a) =
      .ok (IsWithinSlotRange.isWithinSlotRangeNat m (toCurrArgs a)) :=
    IsWithinSlotRange.ref_eq_ok hslot zero_lt_2_64 hcur hdur hclock
      (by simpa [toCurrArgs] using hafter)
      (by simpa [toCurrArgs] using hend)
  have hp_ok : IsWithinSlotRange.ref m (toPrevArgs a) =
      .ok (IsWithinSlotRange.isWithinSlotRangeNat m (toPrevArgs a)) := by
    refine IsWithinSlotRange.ref_eq_ok
      (show (toPrevArgs a).slot < 2 ^ 64 by change a.slot - 1 < 2 ^ 64; omega)
      zero_lt_2_64 hcur hdur hclock ?_ ?_
    · change a.slot - 1 + 0 + 1 < 2 ^ 64; omega
    · have hmul : (a.slot - 1 + 0 + 1) * IsWithinSlotRange.slotDurationMs m (toPrevArgs a) ≤
          (a.slot + 1) * IsWithinSlotRange.slotDurationMs m (toCurrArgs a) :=
        Nat.mul_le_mul_right _ (by omega)
      change IsWithinSlotRange.genesisTimeMs m (toPrevArgs a) +
        (a.slot - 1 + 0 + 1) * IsWithinSlotRange.slotDurationMs m (toPrevArgs a) +
        IsWithinSlotRange.disparity m (toPrevArgs a) < 2 ^ 64
      have hg : IsWithinSlotRange.genesisTimeMs m (toPrevArgs a) =
          IsWithinSlotRange.genesisTimeMs m (toCurrArgs a) := rfl
      have hd : IsWithinSlotRange.disparity m (toPrevArgs a) =
          IsWithinSlotRange.disparity m (toCurrArgs a) := rfl
      rw [hg, hd]
      omega
  have hcfg : IsWithinSlotRange.configAt m (toPrevArgs a) = IsWithinSlotRange.configAt m (toCurrArgs a) := rfl
  have hst : IsWithinSlotRange.storeAt m (toPrevArgs a) = IsWithinSlotRange.storeAt m (toCurrArgs a) := rfl
  have hzero : (0 : UInt64) = UInt64.ofNat 0 := rfl
  have h1' : EthLib.Consensus.Store.isWithinSlotRange (IsWithinSlotRange.configAt m (toCurrArgs a))
      (IsWithinSlotRange.storeAt m (toCurrArgs a)) (UInt64.ofNat a.slot) 0
      (UInt64.ofNat a.current_time_ms) =
      .ok (IsWithinSlotRange.isWithinSlotRangeNat m (toCurrArgs a)) := hc_ok
  have h2' : EthLib.Consensus.Store.isWithinSlotRange (IsWithinSlotRange.configAt m (toCurrArgs a))
      (IsWithinSlotRange.storeAt m (toCurrArgs a)) (UInt64.ofNat (a.slot - 1)) 0
      (UInt64.ofNat a.current_time_ms) =
      .ok (IsWithinSlotRange.isWithinSlotRangeNat m (toPrevArgs a)) := by
    rw [hzero, ← hcfg, ← hst]; exact hp_ok
  have hsub := subChecked_one_ok hpos hslot
  unfold ref EthLib.Consensus.Store.isCurrentOrNextSlot EthLib.Consensus.Store.isCurrentSlot
  simp only [h1', bind, Except.bind, hsub, Except.mapError, h2', pure, Except.pure]
  rfl

/-- Return value (`0` or `1`) matching `EthLib.Consensus.Store.isCurrentOrNextSlot` whenever it
succeeds, and returning `if isCurrentOrNextSlotNat m a then 1 else 0` when an upper-bound
computation overflows `u64` (saturated to `UINT64_MAX` in `lantern_is_within_slot_range`). -/
def expectedFlag (m : Memory) (a : Args) : Nat :=
  match ref m a with
  | .ok b => if b then 1 else 0
  | .error _ => if isCurrentOrNextSlotNat m a then 1 else 0

theorem expectedFlag_eq (m : Memory) (a : Args)
    (hpos : 0 < a.slot) (hslot : a.slot < 2 ^ 64) (hcur : a.current_time_ms < 2 ^ 64) :
    expectedFlag m a = if isCurrentOrNextSlotNat m a then 1 else 0 := by
  unfold expectedFlag
  cases h : ref m a with
  | ok b => rw [ref_eq_when_ok hpos hslot hcur h]
  | error _ => rfl

theorem expectedFlag_eq_compose (m : Memory) (a : Args)
    (hpos : 0 < a.slot) (hslot : a.slot < 2 ^ 64) (hcur : a.current_time_ms < 2 ^ 64) :
    expectedFlag m a =
      if IsWithinSlotRange.expectedFlag m (toCurrArgs a) ≠ 0 then 1
      else IsWithinSlotRange.expectedFlag m (toPrevArgs a) := by
  rw [expectedFlag_eq m a hpos hslot hcur,
    IsWithinSlotRange.expectedFlag_eq m (toCurrArgs a) hslot zero_lt_2_64 hcur,
    IsWithinSlotRange.expectedFlag_eq m (toPrevArgs a)
      (show (toPrevArgs a).slot < 2 ^ 64 by change a.slot - 1 < 2 ^ 64; omega) zero_lt_2_64 hcur]
  unfold isCurrentOrNextSlotNat
  cases IsWithinSlotRange.isWithinSlotRangeNat m (toCurrArgs a) <;>
    cases IsWithinSlotRange.isWithinSlotRangeNat m (toPrevArgs a) <;> simp

/-- Caller must:
- `store` points to an 8-byte aligned, non-wrapping `STORE_FIXED`-byte (`2224`-byte) `Store` buffer.
- `slot` and `current_time_ms` are 64-bit unsigned integers passed in ABI registers, with `0 < slot`.
- `store.config.SLOT_DURATION_MS` is nonzero (`0 < slotDurationMs m (toCurrArgs a)`).
- `current_time_ms + store.config.MAXIMUM_GOSSIP_CLOCK_DISPARITY < 2^64 - 1`. -/
def entry (m : Memory) (a : Args) : Prop :=
  a.store % 8 = 0 ∧ Fits a.store IsWithinSlotRange.STORE_FIXED ∧
  0 < a.slot ∧ a.slot < 2 ^ 64 ∧ a.current_time_ms < 2 ^ 64 ∧
  0 < IsWithinSlotRange.slotDurationMs m (toCurrArgs a) ∧
  a.current_time_ms + IsWithinSlotRange.disparity m (toCurrArgs a) < 2 ^ 64 - 1

theorem entry_toCurr {m : Memory} {a : Args} (h : entry m a) :
    IsWithinSlotRange.entry m (toCurrArgs a) :=
  ⟨h.1, h.2.1, h.2.2.2.1, zero_lt_2_64, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem entry_toPrev {m : Memory} {a : Args} (h : entry m a) :
    IsWithinSlotRange.entry m (toPrevArgs a) :=
  ⟨h.1, h.2.1, by have := h.2.2.1; have := h.2.2.2.1; change a.slot - 1 < 2 ^ 64; omega,
   zero_lt_2_64, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Declared readable footprint: the `STORE_FIXED`-byte `Store` buffer. -/
def readable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.store IsWithinSlotRange.STORE_FIXED p

/-- Reference behaviour: leaves all non-stack memory unchanged (via `Spec.Guarantees.unchanged`) and
returns `1` when `current_time_ms` is within slot `slot` or `slot - 1` with
`MAXIMUM_GOSSIP_CLOCK_DISPARITY` at both ends, else `0`. -/
def result (m : Memory) (a : Args) (status : Nat) (_m' : Memory) : Prop :=
  status = expectedFlag m a

/-- Documented stack bound per ISA (`docs/reference/networking.md`, including `lantern_is_within_slot_range`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 56
  | .arm64 => 48
  | .riscv64 => 48

/-- ISA-independent contract for `lantern_is_current_or_next_slot`
(`docs/reference/networking.md`, Role L1, `gloas`). -/
def spec : Spec Args where
  name := "lantern_is_current_or_next_slot"
  entry := entry
  readable := readable
  writable := fun _ _ _ => False
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => False
  secret := fun _ _ _ => False
  callees := ["lantern_is_within_slot_range"]
  effects := fun _ _ _ effs => effs = []
  stackBound isa _ _ := stackBytes isa

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro _ _ _ _ _ hs _
  cases hs

end Lantern.Reference.IsCurrentOrNextSlot
