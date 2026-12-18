import LanternProofs.SrLayout
import LanternReference.StateCacheSize

namespace Lantern.Reference.StateCacheSize

open Lantern.Models Lantern.Contract

variable {m b : Memory} {a : Args} {p : Address}

theorem writable : SrLayout.Writable a.plan p ↔ Writable a p := by
  refine ⟨?_,Or.inl⟩
  rintro (hw | hw)
  · exact hw
  · exact (Nat.not_lt_zero _ hw.2).elim

theorem returns {status : Nat} (hr : SrLayout.result m a.plan status b) :
    result m a status b := ⟨hr.1,hr.2.1⟩

theorem borrow (he : Entry m a) (same : ∀ q, Readable a q → b q = m q) :
    SrLayout.Entry b a.plan := by
  have read {p : Nat} (g : SrLayout.Grant a.plan false p) :
      u64At b p = u64At m p := by
    apply SaturatingSub.u64At_of_sameBytes
    exact fun j hj => same _ (g.inside _ (SrLayout.byteIn g.fits hj))
  have word (d : Nat) (lim : d + 8 ≤ SrLayout.header a.plan.rows) :
      u64At b (a.plan.table+d) = u64At m (a.plan.table+d) := by
    have ht := he.tableFit
    unfold Fits at ht
    apply SaturatingSub.u64At_of_sameBytes
    intro j hj
    apply same
    apply Or.inr
    unfold Within
    rw [SrLayout.addrNat (by omega)]
    omega
  refine { he with countEq := (read he.countWord).trans he.countEq
                   tableEq := (read he.fixedWord).trans he.tableEq
                   reserved := ⟨(word 8 (by unfold SrLayout.header;omega)).trans he.reserved.1,
                     (word 16 (by unfold SrLayout.header;omega)).trans he.reserved.2⟩
                   encoded := ?_ }
  have aux (rs : List SrLayout.Row) (d : Nat) (lim : d+48*rs.length ≤ SrLayout.header a.plan.rows)
      (h : SrLayout.Encoded m (a.plan.table+d) rs) : SrLayout.Encoded b (a.plan.table+d) rs := by
    induction rs generalizing d with
    | nil => trivial
    | cons z rest ih =>
      rw [List.length_cons] at lim
      refine ⟨?_,?_⟩
      · unfold SrLayout.Row.encoded
        rw [word d (by omega),Nat.add_assoc,Nat.add_assoc,Nat.add_assoc,Nat.add_assoc,Nat.add_assoc,
          word (d+8) (by omega),word (d+16) (by omega),word (d+24) (by omega),
          word (d+32) (by omega),word (d+40) (by omega)]
        exact h.1
      · rw [Nat.add_assoc]
        exact ih (d+48) (by omega) (by rw [← Nat.add_assoc];exact h.2)
  exact aux _ _ (Nat.le_refl _) he.encoded

end Lantern.Reference.StateCacheSize
