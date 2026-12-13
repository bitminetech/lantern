import LanternReference.DbSize

namespace Lantern.Proofs.DbSize

open Lantern.Reference Lantern.Reference.DbSize

/-- Distinct forward paths through the sizing leaf, including the point of failure. -/
inductive Exit where
  | zeroRoots | invalidRoots | rootOverflow | slotOverflow
  | partsOverflow | fixedOverflow | success
  deriving DecidableEq, Repr

def exitFor (slots roots : Nat) : Exit :=
  if roots = 0 then .zeroRoots
  else if ¬ roots.isPowerOfTwo then .invalidRoots
  else if 2 ^ 64 ≤ roots * 8 then .rootOverflow
  else if 2 ^ 64 ≤ slots * 104 then .slotOverflow
  else if 2 ^ 64 ≤ roots * 8 + slots * 104 then .partsOverflow
  else if 2 ^ 64 ≤ exactSize slots roots then .fixedOverflow
  else .success

def outcome (m : Memory) (a : Args) : Exit :=
  exitFor (u64At m a.room) (u64At m (a.room + 8))

theorem exitSuccess_iff (s r : Nat) : exitFor s r = .success ↔ accepts s r := by
  change (if r = 0 then _ else if ¬r.isPowerOfTwo then _ else if 2 ^ 64 ≤ r * 8 then _
    else if 2 ^ 64 ≤ s * 104 then _ else if 2 ^ 64 ≤ r * 8 + s * 104 then _
    else if 2 ^ 64 ≤ r * 8 + s * 104 + 64 then _ else _) = Exit.success ↔
    r.isPowerOfTwo ∧ r * 8 + s * 104 + 64 < 2 ^ 64
  by_cases hz : r = 0
  · simp [hz, Nat.not_isPowerOfTwo_zero]
  · by_cases hp : r.isPowerOfTwo
    · simp only [hz, hp, not_true_eq_false, ite_false, true_and]
      split
      · simp; omega
      · split
        · simp; omega
        · split
          · simp; omega
          · split <;> simp <;> omega
    · simp [hz, hp]

theorem addr_exact {n : Nat} (hn : n < 2 ^ 64) : (addr n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem addr_zero_iff {n : Nat} (hn : n < 2 ^ 64) : addr n = 0#64 ↔ n = 0 := by
  rw [BitVec.toNat_eq, addr_exact hn]
  rfl

theorem rootsTest {r : Nat} (hr : r < 2 ^ 64) (hn : r ≠ 0) :
    addr r &&& (addr r - 1#64) = 0#64 ↔ r.isPowerOfTwo := by
  have hm : addr r - 1#64 = addr (r - 1) := by
    rw [BitVec.toNat_eq, BitVec.toNat_sub, addr_exact hr, addr_exact (by omega : r - 1 < 2 ^ 64)]
    change (2 ^ 64 - 1 + r) % 2 ^ 64 = r - 1
    rw [show 2 ^ 64 - 1 + r = r - 1 + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  rw [hm, BitVec.toNat_eq, BitVec.toNat_and, addr_exact hr,
    addr_exact (by omega : r - 1 < 2 ^ 64)]
  exact Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hn

theorem rootBytesHigh {r : Nat} (hr : r < 2 ^ 64) :
    (addr r >>> 61) = 0#64 ↔ r * 8 < 2 ^ 64 := by
  rw [BitVec.toNat_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, addr_exact hr]
  change r / 2 ^ 61 = 0 ↔ _
  omega

theorem rootBytesLow (r : Nat) : addr r <<< 3 = addr (r * 8) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 3 = addr 8 by decide,
    ← BitVec.ofNat_mul]

theorem slotProduct128 {s : Nat} (hs : s < 2 ^ 64) :
    (addr s).zeroExtend 128 * (104#128) = BitVec.ofNat 128 (s * 104) := by
  rw [BitVec.toNat_eq]
  change (BitVec.setWidth 128 (addr s) * 104#128).toNat = _
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 128)]
  simp only [addr_exact hs, show (104#128).toNat = 104 by decide, BitVec.toNat_ofNat]

theorem highProductTest {s : Nat} (hs : s < 2 ^ 64) :
    (((addr s).zeroExtend 128 * (104#128)) >>> 64).truncate 64 = 0#64 ↔
      s * 104 < 2 ^ 64 := by
  rw [slotProduct128 hs, BitVec.toNat_eq]
  change (BitVec.setWidth 64 (BitVec.ofNat 128 (s * 104) >>> 64)).toNat = _ ↔ _
  rw [BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : s * 104 < 2 ^ 128),
    Nat.mod_eq_of_lt (by omega : s * 104 / 2 ^ 64 < 2 ^ 64)]
  change s * 104 / 2 ^ 64 = 0 ↔ _
  omega

theorem addCarry {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (addr (x + y)).toNat < (addr x).toNat ↔ 2 ^ 64 ≤ x + y := by
  rw [addr_exact hx, BitVec.toNat_ofNat]
  by_cases h : x + y < 2 ^ 64
  · rw [Nat.mod_eq_of_lt h]
    omega
  · omega

end Lantern.Proofs.DbSize
