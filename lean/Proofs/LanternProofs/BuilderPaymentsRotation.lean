import LanternProofs.BuilderPaymentsMemory

namespace Lantern.Proofs.ProcessBuilderPendingPayments

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.ProcessBuilderPendingPayments
open EthLib.Consensus (BuilderPendingPayment BuilderPendingWithdrawal processBuilderPendingPayments
  getBuilderPaymentQuorumThreshold shiftPayments releasedPayments)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {p n i j k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)
variable {d : Memory}

def finalCount (a : Args) := a.count+(indices a (slots a)).length

structure Rotating (m : Memory) (a : Args) (b : Memory) (j : Nat) : Prop where
  frame : Unchanged m a b
  released : Released a (slots a) b
  size : u64At b (header a+8) = finalCount a
  words : ∀ l, l < 14*slots a → u64At b (pay a l) =
    (if l < j ∨ (7*slots a ≤ l ∧ l < 7*slots a+j) then shifted a l else a.words l).toNat

theorem startRotation (he : Entry m a) (en : sufficient a) (h : Progress m a b (slots a))
    (wr : Wrote b c (header a+8) 8 (finalCount a)) :
    Rotating m a c 0 := by
  have := padding he
  refine ⟨h.frame.push (countSpan he) wr,
    releaseKeep he en (Nat.le_refl _) h.released wr (by unfold entryAt Apart at *;omega),
    wr.value,?_⟩
  intro l hl
  rw [ite_eq_right (by omega),keep wr (paySpan he hl).fit (by unfold header pay used Apart at *;omega)]
  exact h.words _ hl

theorem Rotating.read (h : Rotating m a b j) (hj : j < 7*slots a) :
    u64At b (pay a (7*slots a+j)) = (a.words (7*slots a+j)).toNat := by
  rw [h.words _ (by omega),ite_eq_right (by omega)]

theorem Rotating.push (he : Entry m a) (en : sufficient a) (h : Rotating m a b j)
    (hj : j < 7*slots a) (w : Wrote b c (pay a j) 8 (a.words (7*slots a+j)).toNat)
    (z : Wrote c d (pay a (7*slots a+j)) 8 0) :
    Rotating m a d (j+1) := by
  have := padding he
  have lo : j < 14*slots a := by omega
  have hi : 7*slots a+j < 14*slots a := by omega
  have old := releaseKeep he en (Nat.le_refl _) h.released w (by
    unfold entryAt pay Apart at *;omega)
  refine ⟨(h.frame.push (paySpan he lo).toOutput w).push (paySpan he hi).toOutput z,
    releaseKeep he en (Nat.le_refl _) old z (by unfold entryAt pay Apart at *;omega),?_,?_⟩
  · rw [keep z (countSpan he).fit (by unfold pay Apart at *;omega),
      keep w (countSpan he).fit (by unfold pay Apart at *;omega),h.size]
  · intro l hl
    by_cases high : l = 7*slots a+j
    · subst l
      rw [u64At,z.value,ite_eq_left (by omega),shifted,ite_eq_right (by omega)]
      rfl
    rw [keep z (paySpan he hl).fit (by unfold pay Apart;omega)]
    by_cases low : l = j
    · subst l
      rw [u64At,w.value,ite_eq_left (by omega),shifted,ite_eq_left hj]
    rw [keep w (paySpan he hl).fit (by unfold pay Apart;omega),h.words _ hl]
    split <;> split <;> first | rfl | omega

theorem finish (he : Entry m a) (en : sufficient a) (ok : total a < 2^64)
    (h : Rotating m a b (7*slots a)) (wr : Wrote b c a.out 8 0) :
    Unchanged m a c ∧ Result m a 0 c := by
  have := bounds he
  have := padding he
  have := he.stateOut
  have := en.1
  have := lengthLe a (slots a)
  rw [Result,ite_eq_left en,ite_eq_right (Nat.not_le.mpr ok)]
  refine ⟨h.frame.push (outSpan he) wr,rfl,⟨by decide,wr.value⟩,?_,
    releaseKeep he en (Nat.le_refl _) h.released wr (by
      unfold entryAt Apart room used at *;omega),?_,agreement he ok⟩
  · have size : u64At c (header a+8) = finalCount a := by
      rw [keep wr (countSpan he).fit (by unfold header pay used Apart at *;omega),h.size]
    unfold finalCount at size
    exact ⟨size ▸ GetTotalActiveBalance.u64At_lt c _,size⟩
  · intro l hl
    rw [keep wr (paySpan he hl).fit (by unfold header pay used Apart at *;omega),h.words l hl,
      ite_eq_left (by omega)]

theorem overflow (he : Entry m a) (en : sufficient a) (bad : 2^64 ≤ total a)
    (wr : Wrote m c a.out 8 4) :
    Unchanged m a c ∧ Result m a 0 c := by
  rw [Result,ite_eq_left en,ite_eq_left bad]
  have fr : Unchanged m a m := fun _ _ => rfl
  refine ⟨fr.push (outSpan he) wr,rfl,⟨by decide,wr.value⟩,qOverflow he bad,?_⟩
  intro q hq
  apply wr.frame
  have := he.stateOut
  unfold Within Apart at *
  omega

end Lantern.Proofs.ProcessBuilderPendingPayments
