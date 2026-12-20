import LanternReference.SaturatingSub
import LanternReference.BlockRoom

namespace Lantern.Reference.BlockRoom
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c : Memory} {i j k n p h pos q : Nat} {ns : List Nat}

def Access (a : Args) (w : Bool) := if w then Writable a else Readable a

structure Grant (a : Args) (w : Bool) (p : Nat) : Prop where
  fits : Fits p 8
  aligned : p % 8 = 0
  inside : ∀ q, Within p 8 q → Access a w q

theorem byteIn (fit : Fits p n) (lt : i < n) : Within p n (addr (p+i)) := by
  unfold Within
  unfold Fits at fit
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega

theorem Grant.byte {w : Bool} (g : Grant a w p) (lt : i < 8) : Access a w (addr p + addr i) := by
  rw [← BitVec.ofNat_add]
  exact g.inside _ (byteIn g.fits lt)


abbrev cap := 2^64

theorem Entry.apart (_ : Entry m a) {x : Address} (_ : Readable a x) : ¬Writable a x := id

theorem Entry.stateWord (he : Entry m a)
    (lo : a.state ≤ p) (hi : p+8 ≤ a.state+a.extent) (al : p%8=0) : Grant a false p := by
  have := he.stateFit
  unfold Fits at this
  refine ⟨by unfold Fits;omega,al,fun q hq => Or.inl ?_⟩
  unfold Within at *;omega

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


structure Walk (m : Memory) (a : Args) (p : Nat) (ns : List Nat) : Prop where
  lo : a.state ≤ p
  hi : p + ns.sum ≤ a.state+a.extent
  aligned : p%8 = 0
  remain : SlotsRoom.Nested m p ns

theorem Walk.read (w : Walk m a p (n::ns)) : u64At m p = n := by
  obtain ⟨h,_⟩ := w.remain
  exact h

theorem Walk.next (w : Walk m a p (n::ns)) : Walk m a (p+n) ns := by
  obtain ⟨_,_,al,tail⟩ := w.remain
  have := w.lo
  have := w.aligned
  have hi := w.hi
  rw [List.sum_cons] at hi
  exact ⟨by omega,by omega,by omega,tail⟩

theorem Walk.word (w : Walk m a p (n::ns)) (he : Entry m a) : Grant a false p := by
  obtain ⟨_,lower,_⟩ := w.remain
  have hi := w.hi
  rw [List.sum_cons] at hi
  exact he.stateWord w.lo (by omega) w.aligned

end Lantern.Reference.BlockRoom
