import LanternReference.SaturatingSub
import LanternProofs.SrLayout.Run

namespace Lantern.Reference.SrLayout
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c d : Memory} {i j k n p h pos : Nat} {r : Row} {rs : List Row}

theorem addrNat {n : Nat} (h : n < 2^64) : (addr n).toNat = n :=
  (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h)

theorem notZero (lo : 0 < n) (hi : n < 2^64) : addr n ≠ 0 := by
  intro eq
  have := addrNat hi
  rw [eq] at this
  change 0 = n at this;omega

theorem addrPlus (p n : Nat) : addr p + addr n = addr (p+n) := (BitVec.ofNat_add ..).symm

theorem addrMinus (le : n ≤ p) : addr p - addr n = addr (p-n) := by
  have eq := addrPlus (p-n) n
  rw [Nat.sub_add_cancel le] at eq
  bv_omega

theorem addrMul (p n : Nat) : addr p * addr n = addr (p*n) := (BitVec.ofNat_mul ..).symm

theorem leftShift (n i : Nat) : addr n <<< i = addr (2^i*n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  rw [Nat.mul_comm (n % _),Nat.mul_mod_mod]

theorem rightShift (n i : Nat) (h : n < 2^64) : addr n >>> i = addr (n/2^i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,addrNat h,Nat.shiftRight_eq_div_pow,
    addrNat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h)]

theorem Row.Valid.leaves (hv : r.Valid) (hn : n ≤ 2^40) : r.leaves n < 2^42 := by
  have := hv.2.1
  have := hv.bias
  have := Nat.div_le_self (n+r.bias) (2^r.shift)
  unfold Row.leaves;split <;> omega

theorem rounded (hv : r.Valid) (he : Entry m a) (dynamic : r.fixed = 0) :
    (addr a.count + addr r.bias) >>> r.shift = addr (r.leaves a.count) := by
  have := hv.bias
  have := he.countBound
  rw [addrPlus,rightShift _ _ (by omega),Row.leaves,ite_eq_left dynamic]

theorem fixedLeaves (n : Nat) (fixed : r.fixed ≠ 0) : addr r.fixed = addr (r.leaves n) := by
  rw [Row.leaves,ite_eq_right fixed]

theorem clipFirst (hv : r.Valid) (he : Entry m a) :
    (if (addr (r.leaves a.count)).toNat < (addr r.prior).toNat then (0 : Address)
     else addr (r.leaves a.count) - addr r.prior) = addr (r.leaves a.count-r.prior) := by
  have := hv.leaves he.countBound
  have := hv.2.2.2.2.1
  rw [addrNat (by omega),addrNat (by omega)]
  split
  · rw [Nat.sub_eq_zero_of_le (by omega)];rfl
  · exact addrMinus (by omega)

theorem clipLast (hv : r.Valid) (he : Entry m a) :
    let left := addr (r.leaves a.count-r.prior)
    (if left.toNat < (addr r.limit).toNat then left else addr r.limit) = addr (r.cap a.count) := by
  have := hv.leaves he.countBound
  have := hv.2.2.2.2.2
  dsimp only
  rw [addrNat (by omega),addrNat (by omega),Row.cap]
  split
  · rw [Nat.min_eq_left (by omega)]
  · rw [Nat.min_eq_right (by omega)]

def Args.dest (a : Args) (h : Nat) := if a.trees = 0 then 0 else a.base+h

theorem Entry.dest0 (he : Entry m a) : a.trees = a.dest 24 := by
  unfold Args.dest
  split
  · assumption
  · exact (he.region (by assumption)).1.symm

theorem Cursor.destNe (cur : Cursor m a h pos (r::rs)) (he : Entry m a)
    (nz : a.trees ≠ 0) : addr (a.dest h) ≠ 0 := by
  have := cur.hdr
  rw [List.length_cons] at this
  have := cur.floor
  have := (he.region nz).2.2.1
  have := (needBounds a).1
  rw [Args.dest,ite_eq_right nz]
  exact notZero (by omega) (by omega)

theorem destCell (h : Nat) (nz : a.trees ≠ 0)
    (i : Nat) : addr (a.dest h) + addr i = addr (a.base+h+i) := by
  rw [Args.dest,ite_eq_right nz,addrPlus]

theorem Entry.baseWord (he : Entry m a) (nz : a.trees ≠ 0) :
    addr a.trees - 24 = addr a.base :=
  addrMinus (he.prefixRoom nz)

end Lantern.Reference.SrLayout
