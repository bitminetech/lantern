import LanternReference.StoreCopy
import LanternProofs.ForkDataRoot
import LanternProofs.StoreResizeMemory

namespace Lantern.Proofs.StoreCopy

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.StoreCopy
open Lantern.Reference.StoreSize (nodeStride validatorStride fixedBytes)
open Lantern.Reference.ForkDataRoot (Wrote)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {p n i j k : Nat}


open AddBuilderToRegistry (addrVal addrZero addrDiff)
abbrev offsetOf (a : Args) := start a

theorem decLeft {i n : Nat} (hi : i < n) :
    addr (n-i)-1 = addr (n-(i+1)) := addrDiff (by omega : 1 ≤ n-i)

theorem nonzero {i n : Nat} (hi : i < n) (small : n < 2^64) :
    addr (n-(i+1)) ≠ 0#64 ↔ i+1 < n := by
  rw [Ne,addrZero (by omega)]
  omega

theorem plusAddr (x y z : Nat) (eq : x+y = z) :
    addr x + addr y = addr z := by rw [← eq];exact (BitVec.ofNat_add _ _).symm

theorem rightShift (small : n < 2^64) (i : Nat) :
    addr n >>> i = addr (n >>> i) := by
  apply BitVec.eq_of_toNat_eq
  have lt := Nat.lt_of_le_of_lt (Nat.shiftRight_le n i) small
  rw [BitVec.toNat_ushiftRight,addrVal small,addrVal lt]


theorem leftShift (n i : Nat) : addr n <<< i = addr (n*2^i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.mod_mul_mod]

theorem carry (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    (addr (x+y)).toNat < (addr x).toNat ↔ 2^64 ≤ x+y := by
  rw [addrVal hx,BitVec.toNat_ofNat];omega

theorem strideLt (a : Args) : nodeStride a.preset < 2^64 := StoreSize.stride_lt _
theorem slotShift (he : Entry m a) : addr (a.capacity-offsetOf a) >>> (5:Nat) = addr (slots a) := by
  have := bounds he
  rw [rightShift (by omega),Nat.shiftRight_eq_div_pow]
  rfl

theorem highZero (he : Entry m a) :
    addr (allocated a / 2^64) ≠ 0#64 ↔ 2^64 ≤ allocated a := by
  have := bounds he
  have h : allocated a ≤ (2^64-1)*(2^64-1) :=
    Nat.mul_le_mul (by omega) (Nat.le_pred_of_lt (strideLt a))
  rw [Ne,addrZero (by omega)]
  omega

theorem more (he : Entry m a) (en : sufficient a) :
    addr (a.validators-a.count) = 0#64 ↔ a.count = a.validators := by
  have := bounds he
  have := enough en
  rw [addrZero (by omega)]
  omega

end Lantern.Proofs.StoreCopy
