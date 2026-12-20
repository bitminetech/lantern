import LanternReference.SaturatingSub
import LanternReference.AttestationScore

namespace Lantern.Reference.AttestationScore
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


theorem Entry.outWord (he : Entry m a) : Grant a true a.out :=
  ⟨he.outFit,he.outAligned,fun _ h => h⟩

abbrev cap := 2^64

theorem Entry.apart (he : Entry m a) {x : Address} (hx : Readable a x) : ¬Writable a x := by
  have := he.apartStore
  have := he.apartQuery
  unfold Readable Within at hx
  unfold Writable Within
  unfold Apart at *
  omega

theorem Entry.storeWord (he : Entry m a)
    (lo : a.store ≤ p) (hi : p+8 ≤ a.store+a.extent) (al : p%8=0) : Grant a false p := by
  have := he.storeFit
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


theorem Entry.queryWord (he : Entry m a) (h : i = 0 ∨ i = 8) : Grant a false (a.query+i) := by
  have := he.queryAligned
  have := he.queryFit
  unfold Fits at this
  refine ⟨by unfold Fits; omega, by omega,fun q hq => Or.inr ?_⟩
  unfold Within at *; omega

theorem Entry.headerWord (he : Entry m a) (hi : i ≤ 288) (al : i%8 = 0) :
    Grant a false (a.store+i) := by
  have h := he.room
  have g := he.endFits
  have := he.storeAligned
  unfold member node base offset Ancestor.start at *
  exact he.storeWord (by omega) (by omega) (by omega)

theorem Entry.memberWord (he : Entry m a) (hi : i < a.validators)
    (hf : k = 0 ∨ k = 8 ∨ k = 16 ∨ k = 24) : Grant a false (member a i+k) := by
  have := he.storeAligned
  have := he.aligned
  have h := he.endFits
  unfold member at *
  exact he.storeWord (by omega) (by omega) (by omega)

theorem Entry.nodeWord (he : Entry m a) (hi : i < a.nodes)
    (hf : k = 64 ∨ k = 80 ∨ k = 208 ∨ k = 256 ∨ k = 264) : Grant a false (node a i+k) := by
  have := he.storeAligned
  have h := he.room
  have g := he.endFits
  unfold node base offset member Ancestor.start at *
  cases hp : a.preset <;> simp only [hp,stride,StoreSize.stride_mainnet,StoreSize.stride_minimal] at h ⊢ <;>
    exact he.storeWord (by omega) (by omega) (by omega)

theorem Entry.countFit (he : Entry m a) : 2 * a.validators + 1 < cap := by
  have := he.endFits
  have g := he.storeFit
  unfold member at this
  unfold Fits at g
  unfold cap
  omega

theorem Entry.offsetFit (he : Entry m a) (hi : i < a.nodes) : offset a i < cap := by
  have h := (he.nodeWord hi (k:=64) (by simp)).fits
  unfold Fits node at h
  unfold cap
  omega

theorem offsetEq (a : Args) (i j : Nat) : offset a i = offset a j ↔ i = j := by
  unfold offset
  cases a.preset <;> simp [stride] <;> omega

def packed (n w : Nat) := n*2 + if w < cap then 0 else 1
def subtotal (w : Nat) := w % cap

end Lantern.Reference.AttestationScore
