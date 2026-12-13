import EthLib.Base.Uint64
import Init.Data.Nat.Power2
import LanternReference.Common

/-! The stored-history layout from docs/reference/db.md, with pinned EthLib
checked arithmetic for all portable size operations. -/

namespace Lantern.Reference.DbSize

open Lantern.Models Lantern.Contract

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

structure Args where
  preset : Preset
  room : Nat
  size : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) : List Nat := [a.room, a.size]

abbrev fixedBytes : Nat := 64
abbrev slotStride : Nat := 104
abbrev rootStride : Nat := 8

def exactSize (slots roots : Nat) : Nat :=
  roots * rootStride + slots * slotStride + fixedBytes

def checkedSize (slots roots : UInt64) : Except EthLib.Base.ArithError UInt64 :=
  if roots.toNat.isPowerOfTwo then do
    let rootBytes ← EthLib.Base.Uint64.mulChecked roots (UInt64.ofNat rootStride)
    let slotBytes ← EthLib.Base.Uint64.mulChecked slots (UInt64.ofNat slotStride)
    let parts ← EthLib.Base.Uint64.addChecked rootBytes slotBytes
    EthLib.Base.Uint64.addChecked parts (UInt64.ofNat fixedBytes)
  else .error .overflow

private theorem checkedMul (a b : UInt64) :
    EthLib.Base.Uint64.mulChecked a b =
      if a.toNat * b.toNat < 2 ^ 64 then
        .ok (UInt64.ofNat (a.toNat * b.toNat)) else .error .overflow := by
  unfold EthLib.Base.Uint64.mulChecked
  split <;> rfl

private theorem checkedAdd (a b : UInt64) :
    EthLib.Base.Uint64.addChecked a b =
      if a.toNat + b.toNat < 2 ^ 64 then
        .ok (UInt64.ofNat (a.toNat + b.toNat)) else .error .overflow := by
  unfold EthLib.Base.Uint64.addChecked
  split <;> rfl

theorem checkedSize_eq (slots roots : UInt64) :
    checkedSize slots roots =
      if roots.toNat.isPowerOfTwo ∧ exactSize slots.toNat roots.toNat < 2 ^ 64 then
        .ok (UInt64.ofNat (exactSize slots.toNat roots.toNat))
      else .error .overflow := by
  by_cases hp : roots.toNat.isPowerOfTwo
  · simp only [checkedSize, hp, ite_true, true_and, checkedMul,
      show (UInt64.ofNat rootStride).toNat = 8 by decide,
      show (UInt64.ofNat slotStride).toNat = 104 by decide]
    by_cases hr : roots.toNat * 8 < 2 ^ 64
    · rw [ite_eq_left hr]
      simp only [Bind.bind, Except.bind]
      by_cases hs : slots.toNat * 104 < 2 ^ 64
      · rw [ite_eq_left hs]
        simp only [Except.bind, checkedAdd, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs]
        by_cases ht : roots.toNat * 8 + slots.toNat * 104 < 2 ^ 64
        · rw [ite_eq_left ht]
          simp only [Except.bind, checkedAdd, UInt64.toNat_ofNat',
            Nat.mod_eq_of_lt ht, show (UInt64.ofNat fixedBytes).toNat = 64 by decide]
          rfl
        · have hn : ¬exactSize slots.toNat roots.toNat < 2 ^ 64 := by
            change ¬roots.toNat * 8 + slots.toNat * 104 + 64 < 2 ^ 64
            omega
          rw [ite_eq_right ht, ite_eq_right hn]
      · have hn : ¬exactSize slots.toNat roots.toNat < 2 ^ 64 := by
          change ¬roots.toNat * 8 + slots.toNat * 104 + 64 < 2 ^ 64
          omega
        rw [ite_eq_right hs, ite_eq_right hn]
    · have hn : ¬exactSize slots.toNat roots.toNat < 2 ^ 64 := by
        change ¬roots.toNat * 8 + slots.toNat * 104 + 64 < 2 ^ 64
        omega
      rw [ite_eq_right hr, ite_eq_right hn]
      rfl
  · simp [checkedSize, hp]

def entry (_m : Memory) (a : Args) : Prop :=
  a.room % 8 = 0 ∧ Fits a.room 16 ∧
  a.size % 8 = 0 ∧ Fits a.size 8 ∧ Apart a.room 16 a.size 8

def readable (_m : Memory) (a : Args) (p : Address) : Prop := Within a.room 16 p
def writable (_m : Memory) (a : Args) (p : Address) : Prop := Within a.size 8 p

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  match checkedSize (UInt64.ofNat (u64At m a.room)) (UInt64.ofNat (u64At m (a.room + 8))) with
  | .ok size => status = Status.OK ∧ HoldsU64 m' a.size size.toNat
  | .error _ => status = Status.INVALID_OVERFLOW ∧ SameBytes m m' a.size 8

def spec : Spec Args where
  name := "lantern_db_size"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ actions => actions = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem readLE_lt (m : Memory) (a k : Nat) : readLE m a k < 256 ^ k := by
  induction k generalizing a with
  | zero => simp [readLE]
  | succ k ih =>
    rw [readLE, Nat.pow_succ]
    have hbyte : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    have hrest := ih (a + 1)
    omega

theorem u64At_lt (m : Memory) (a : Nat) : u64At m a < 2 ^ 64 :=
  readLE_lt m a 8

def accepts (slots roots : Nat) : Prop :=
  roots.isPowerOfTwo ∧ exactSize slots roots < 2 ^ 64

instance (s r : Nat) : Decidable (accepts s r) := inferInstanceAs
  (Decidable (r.isPowerOfTwo ∧ exactSize s r < 2 ^ 64))

theorem result_iff (m : Memory) (a : Args) (status : Nat) (m' : Memory) :
    result m a status m' ↔
      if accepts (u64At m a.room) (u64At m (a.room + 8)) then
        status = Status.OK ∧ HoldsU64 m' a.size (exactSize (u64At m a.room) (u64At m (a.room + 8)))
      else status = Status.INVALID_OVERFLOW ∧ SameBytes m m' a.size 8 := by
  unfold result
  rw [checkedSize_eq, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (u64At_lt m a.room), Nat.mod_eq_of_lt (u64At_lt m (a.room + 8))]
  unfold accepts
  by_cases h : accepts (u64At m a.room) (u64At m (a.room + 8))
  · have h' := h
    change (u64At m (a.room + 8)).isPowerOfTwo ∧ _ at h'
    simp only [h', and_self, ite_true, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h'.2]
  · have h' : ¬((u64At m (a.room + 8)).isPowerOfTwo ∧
        exactSize (u64At m a.room) (u64At m (a.room + 8)) < 2 ^ 64) := h
    simp only [h', ite_false]

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status m' _ _ h
  change result m a status m' at h
  rw [result_iff] at h
  split at h <;> rw [h.1] <;> decide

theorem alignedSize (slots roots : Nat) : exactSize slots roots % 8 = 0 := by
  change (roots * 8 + slots * 104 + 64) % 8 = 0
  omega

theorem positiveSize (slots roots : Nat) (h : accepts slots roots) :
    72 ≤ exactSize slots roots := by
  have := Nat.pos_of_isPowerOfTwo h.1
  change 72 ≤ roots * 8 + slots * 104 + 64
  omega

theorem inRoom {a : Args} {j : Nat} (hFit : Fits a.room 16) (hj : j < 16) :
    Within a.room 16 (addr (a.room + j)) := by
  unfold Fits at hFit
  unfold Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

end Lantern.Reference.DbSize
