import LanternReference.SidecarTime

namespace Lantern.Proofs.SidecarTime
open Lantern.Models Lantern.Reference Lantern.Reference.SidecarTime

theorem exactWord {x : Nat} (hx : x < 2 ^ 64) : (addr x).toNat = x :=
  Nat.mod_eq_of_lt hx

theorem highProduct {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (((addr x).zeroExtend 128 * (addr y).zeroExtend 128) >>> 64).truncate 64 = addr (x * y / 2 ^ 64) := by
  have hb : x * y < 2 ^ 128 := by
    have h := Nat.mul_lt_mul_of_lt_of_le hx (Nat.le_of_lt hy) (by decide : 0 < 2^64)
    exact h
  rw [BitVec.toNat_eq]
  change (BitVec.setWidth 64 ((BitVec.setWidth 128 (addr x) * BitVec.setWidth 128 (addr y)) >>> 64)).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_mul,
    BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 128), BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 128),
    exactWord hx, exactWord hy, Nat.mod_eq_of_lt hb]
  rfl

theorem capLt (n : Nat) : sat n < 2^64 := by unfold sat top; omega

theorem capAdd (x y : Nat) : sat (sat x + y) = sat (x+y) := by unfold sat top; omega

theorem capTest (n : Nat) :
    (if 2^64 ≤ n then addr top else addr n) = addr (sat n) := by
  unfold sat top
  split
  · rw [Nat.min_eq_right (by omega)]
  · rw [Nat.min_eq_left (by omega)]

theorem highZero {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    addr (x*y/2^64) = (0 : BitVec 64) ↔ x*y < 2^64 := by
  have hp : x*y < 2^128 := by
    have h := Nat.mul_lt_mul_of_lt_of_lt hx hy
    exact h
  rw [BitVec.toNat_eq, exactWord (by omega : x*y/2^64 < 2^64)]
  change _ = 0 ↔ _
  omega

theorem capHigh {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    (if addr (x*y/2^64) = (0 : BitVec 64) then addr (x*y) else addr top) = addr (sat (x*y)) := by
  rw [← capTest]
  simp only [highZero hx hy, ← Nat.not_le, ite_not]

def finalizedHit (m : Memory) (a : Args) :=
  field m a 40 * field m a 48 < 2^64 ∧ field m a 0 ≤ field m a 40 * field m a 48
instance (m : Memory) (a : Args) : Decidable (finalizedHit m a) := by unfold finalizedHit; infer_instance

def later (m : Memory) (a : Args) :=
  sat (field m a 24 + field m a 32) < sat (field m a 0 * field m a 8 + field m a 16)
instance (m : Memory) (a : Args) : Decidable (later m a) := by unfold later; infer_instance

def flag (m : Memory) (a : Args) :=
  if sat (field m a 40 * field m a 48) < field m a 0 then top else sat (field m a 40 * field m a 48)

theorem flagLt (m : Memory) (a : Args) : flag m a < 2^64 := by
  unfold flag
  split
  · decide
  · exact capLt _

theorem flagNe {m : Memory} {a : Args} (he : Entry m a) : flag m a ≠ top ↔ finalizedHit m a := by
  unfold flag finalizedHit sat
  have h : field m a 40 * field m a 48 < 2^64 → field m a 40 * field m a 48 ≠ top := by
    rw [he.slots]
    exact FinalizedSlot.noSentinel a.preset
  unfold top at *
  split <;> omega

theorem joinFlags {m : Memory} {a : Args} (he : Entry m a) :
    ((if later m a then 1 else 0 : BitVec 64) ||| (if finalizedHit m a then 1 else 0)) = addr (ref m a) := by
  rw [ref_eq he]
  change _ = addr (if later m a ∨ finalizedHit m a then 1 else 0)
  by_cases h : later m a <;> by_cases g : finalizedHit m a <;> simp only [h,g,ite_true,ite_false,or_false,or_true] <;> rfl

end Lantern.Proofs.SidecarTime
