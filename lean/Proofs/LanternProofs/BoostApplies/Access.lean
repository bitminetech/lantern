import LanternReference.SaturatingSub
import LanternReference.BoostApplies

namespace Lantern.Reference.BoostApplies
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
  have := he.apartScores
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


theorem Entry.scoreWord (he : Entry m a) (h : i = 0 ∨ i = 8) : Grant a false (a.scores+i) := by
  have := he.scoresAligned
  have := he.scoresFit
  unfold Fits at this
  refine ⟨by unfold Fits; omega, by omega,fun q hq => Or.inr ?_⟩
  unfold Within at *; omega

theorem Entry.headerWord (he : Entry m a) (hi : i ≤ 288) (al : i%8 = 0) :
    Grant a false (a.store+i) := by
  have h := he.room
  have g := he.endFits
  have := he.storeAligned
  unfold member node Ancestor.start at *
  exact he.storeWord (by omega) (by omega) (by omega)

theorem Entry.memberWord (he : Entry m a) (hi : i < a.validators)
    (hf : k = 16 ∨ k = 24) : Grant a false (member a i+k) := by
  have := he.storeAligned
  have := he.aligned
  have h := he.endFits
  unfold member at *
  exact he.storeWord (by omega) (by omega) (by omega)

theorem Entry.nodeWord (he : Entry m a) (hi : i < a.nodes)
    (hf : k = 64 ∨ k = 72 ∨ k = 168) : Grant a false (node a i+k) := by
  have := he.storeAligned
  have h := he.room
  have g := he.endFits
  unfold node member Ancestor.start at *
  cases hp : a.preset <;> simp only [hp,stride,StoreSize.stride_mainnet,StoreSize.stride_minimal] at h ⊢ <;>
    exact he.storeWord (by omega) (by omega) (by omega)

theorem Entry.parentWord (he : Entry m a) (hf : k = 64 ∨ k = 72 ∨ k = 168) :
    Grant a false (a.parent+k) := by
  obtain ⟨i, hi, eq⟩ := he.live
  rw [eq]
  exact he.nodeWord hi hf

end Lantern.Reference.BoostApplies
