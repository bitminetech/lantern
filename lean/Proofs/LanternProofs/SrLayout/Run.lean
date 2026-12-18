import LanternReference.SaturatingSub
import LanternProofs.SrLayout.Backend

namespace Lantern.Reference.SrLayout
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c d : Memory} {i j k n p h pos : Nat} {r : Row} {rs : List Row}

variable {S : Type} {isa : Isa} {B : Backend S} {s : S}

theorem Steps.sum (st : Steps m a isa B) (cur : Cursor m a h pos (r::rs))
    {n x y : Nat} {s : S} (acc : Acc (r.cap a.count) n x y) (hs : B.level h pos r n x y s) :
    ∃ t, B.total h pos r t ∧ B.mem t = B.mem s ∧ B.segment s t (reduction isa n) := by
  rw [reduction]
  split
  · rw [List.append_nil];exact st.last cur acc (by assumption) hs
  · rename_i more
    obtain ⟨u,hu,mu,wu⟩ := st.more cur acc more hs
    obtain ⟨t,ht,mt,wt⟩ := st.sum cur (acc.more more) hu
    rw [← List.append_assoc]
    exact ⟨t,ht,mt.trans mu,B.chain wu wt⟩
termination_by n
decreasing_by omega

theorem Steps.zeroes (st : Steps m a isa B) (cur : Cursor m a h pos (r::rs))
    (nz : a.trees ≠ 0) (total : i+n = (levels (r.cap a.count)).2)
    (hs : B.bits h pos r i n s) :
    ∃ t, B.turnAt h (r.next a.count pos) t ∧
      Clear a (B.mem s) (B.mem t) (a.base+r.dirty a.count pos+8*i) n ∧
      B.segment s t (clearing isa (a.base+r.dirty a.count pos+8*i) n) := by
  induction n generalizing s i with
  | zero =>
    obtain ⟨t,ht,mt,wt⟩ := st.cleared cur nz total hs
    exact ⟨t,ht,by rw [mt];exact Clear.nil ..,wt⟩
  | succ n ih =>
    obtain ⟨u,hu,mu,wu⟩ := st.clear cur nz total hs
    obtain ⟨t,ht,mt,wt⟩ := ih (by omega) hu
    rw [show a.base+r.dirty a.count pos+8*(i+1) = a.base+r.dirty a.count pos+8*i+8 by omega] at mt wt
    exact ⟨t,ht,mu.clear mt,B.chain wu wt⟩

theorem Steps.output (st : Steps m a isa B) (he : Entry m a) (cur : Cursor m a h pos (r::rs))
    (pr : Progress m a h pos (r::rs) (B.mem s)) (hs : B.mode h pos r s) :
    ∃ t, B.turnAt h (r.next a.count pos) t ∧ Progress m a (h+48) (r.next a.count pos) rs (B.mem t) ∧
      B.segment s t (emit a h pos r isa) := by
  unfold emit
  split
  · rename_i z
    obtain ⟨t,ht,mt,wt⟩ := st.skip cur z hs
    rw [List.append_nil]
    exact ⟨t,ht,mt.symm ▸ pr.null z,wt⟩
  · rename_i nz
    obtain ⟨u,hu,mu,wu⟩ := st.header cur nz hs
    obtain ⟨t,ht,mt,wt⟩ := st.zeroes cur nz (Nat.zero_add _) hu
    rw [← List.append_assoc]
    exact ⟨t,ht,pr.advance he cur nz mu mt,B.chain wu wt⟩

theorem Steps.loop (st : Steps m a isa B) (he : Entry m a) (cur : Cursor m a h pos rs)
    (pr : Progress m a h pos rs (B.mem s)) (hs : B.atRows h pos rs s) :
    ∃ t, B.done t ∧ result m a 0 (B.mem t) ∧ B.segment s t (route a isa h pos rs) := by
  induction rs generalizing h pos s with
  | nil =>
    rw [Backend.atRows,ite_eq_left rfl] at hs
    obtain ⟨t,ht,mt,wt⟩ := st.final hs
    exact ⟨t,ht,pr.publish he cur mt,wt⟩
  | cons r rs ih =>
    rw [Backend.atRows,ite_eq_right (List.cons_ne_nil r rs)] at hs
    obtain ⟨u,hu,mu,wu⟩ := st.prepare cur hs
    obtain ⟨v,hv,mv,wv⟩ := st.sum cur (Acc.first _) hu
    obtain ⟨y,hy,my,wy⟩ := st.position cur hv
    obtain ⟨z,hz,mz,wz⟩ := st.output he cur (by rw [my,mv,mu];exact pr) hy
    obtain ⟨x,hx,mx,wx⟩ := st.turn cur hz
    obtain ⟨t,ht,mt,wt⟩ := ih cur.next (by rw [mx];exact mz) hx
    rw [route]
    exact ⟨t,ht,mt,B.chain wu (B.chain wv (B.chain wy (B.chain wz (B.chain wx wt))))⟩

theorem Steps.run (st : Steps m a isa B) (he : Entry m a) (hs : B.start s) :
    ∃ t, B.done t ∧ result m a 0 (B.mem t) ∧ B.segment s t (path a isa) := by
  obtain ⟨u,hu,mu,wu⟩ := st.init hs
  have ne : a.rows ≠ [] := by
    have h : 0 < a.rows.length := (tableBounds ..).1
    intro eq;rw [eq] at h;exact (Nat.lt_irrefl _ h)
  obtain ⟨t,ht,mt,wt⟩ := st.loop (s := u) he (Cursor.start he) (Progress.start he mu)
    (by rw [Backend.atRows,ite_eq_right ne];exact hu)
  exact ⟨t,ht,mt,B.chain wu wt⟩

end Lantern.Reference.SrLayout
