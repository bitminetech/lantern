import LanternReference.NodeEth1Reach
import LanternReference.GetMaxPayloadGasLimit

namespace Lantern.Proofs.NodeEth1Reach

open Lantern.Models Lantern.Reference Lantern.Reference.NodeEth1Reach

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

theorem large {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (addr (x * y / 2 ^ 64) ||| ((addr x * addr y) >>> (63 : Nat))) = 0#64 ↔ x * y * 2 < 2 ^ 64 := by
  have hb : x * y < 2 ^ 128 := by
    have h := Nat.mul_lt_mul_of_lt_of_le hx (Nat.le_of_lt hy) (by decide : 0 < 2^64)
    exact h
  rw [BitVec.or_eq_zero_iff, BitVec.toNat_eq, exactWord (by omega : x * y / 2 ^ 64 < 2 ^ 64), BitVec.toNat_eq,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← BitVec.ofNat_mul, BitVec.toNat_ofNat]
  change x * y / 2 ^ 64 = 0 ∧ x * y % 2 ^ 64 / 2 ^ 63 = 0 ↔ _
  omega

theorem twice (x y : Nat) :
    addr x * addr y + addr x * addr y = addr (x * y * 2) := by
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_two]

theorem publicSeconds {m n : Memory} {a : Args} (he : Entry m a)
    (h : ∀ q, spec.readable m a q → ¬spec.secret m a q → m q = n q) : seconds m a = seconds n a := by
  have hh (o : Nat) (ho : o + 8 ≤ 16) : u64At m (a.view + o) = u64At n (a.view + o) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro i hi
    apply h
    · have hf := he.viewFit
      unfold Fits viewBytes at hf
      change Within a.view 16 _
      unfold Within
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    · exact id
  unfold seconds
  rw [show u64At m a.view = u64At n a.view from hh 0 (by decide), hh 8 (by decide)]

end Lantern.Proofs.NodeEth1Reach
