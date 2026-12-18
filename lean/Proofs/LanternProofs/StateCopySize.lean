import LanternReference.SaturatingSub
import LanternProofs.StateCopySize.Backend

namespace Lantern.Reference.StateCopySize
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c : Memory} {i j k n p h pos q : Nat} {z : Part} {rs : List Part} {ns : List Nat}

variable {S : Type} {s : S} {isa : Isa} {B : Backend S}

theorem Steps.sum (st : Steps m a isa B) (cur : Cursor m a h (z::rs))
    (v : Scan m a z i ns) (hs : B.scan h pos z i ns.length s) :
    ∃ t, B.amount h pos z t ∧ B.segment s t (visit isa a z i ns) := by
  induction ns generalizing s i with
  | nil =>
    have h := v.sum
    rw [List.sum_nil,Nat.add_zero] at h
    exact st.last h hs
  | cons n ns ih =>
    obtain ⟨t,ht,seg⟩ := st.more cur v hs
    obtain ⟨u,hu,endSeg⟩ := ih v.next ht
    exact ⟨u,hu,B.chain seg endSeg⟩

theorem Steps.read (st : Steps m a isa B) (cur : Cursor m a h (z::rs))
    (hs : B.row h pos s) :
    ∃ t, B.amount h pos z t ∧ B.segment s t (prepare isa a h z) := by
  obtain ⟨t,ht,seg⟩ := st.load cur hs
  unfold prepare
  split
  · rename_i hz
    obtain ⟨u,hu,s1⟩ := st.beginScan cur hz ht
    obtain ⟨v,hv,s2⟩ := st.sum cur (Scan.start cur.valid hz) hu
    exact ⟨v,hv,B.chain seg (B.chain s1 s2)⟩
  · rename_i hz
    obtain ⟨u,hu,s1⟩ := st.simple cur hz ht
    exact ⟨u,hu,B.chain seg s1⟩

def Completed (B : Backend S) (m : Memory) (a : Args) (n : Nat) (s : S) (l : List Tick) :=
  ∃ t, B.done (status n) t ∧ Output m a n (B.mem t) ∧ B.segment s t l

theorem Completed.prepend {u : S} {xs ys : List Tick}
    (c : Completed B m a n u ys) (seg : B.segment s u xs) :
    Completed B m a n s (xs++ys) := by
  obtain ⟨t,ht,o,w⟩ := c
  exact ⟨t,ht,o,B.chain seg w⟩

theorem Steps.fail (st : Steps m a isa B) (hs : B.failed s) (bad : cap ≤ n) :
    Completed B m a n s (overflow isa) := by
  obtain ⟨t,ht,mem,w⟩ := st.error hs
  exact ⟨t,by rw [status,ite_eq_right (by omega)];exact ht,
    by rw [Output,ite_eq_right (by omega)];exact mem,w⟩

theorem Steps.rows (st : Steps m a isa B) (cur : Cursor m a h rs)
    (hp : pos < cap) (hs : B.row h pos s) :
    Completed B m a (required pos rs) s (route isa a h pos rs) := by
  induction rs generalizing s h pos with
  | nil =>
    obtain ⟨t,ht,post,seg⟩ := st.report cur hp hs
    exact ⟨t,by rw [required,status,ite_eq_left hp];exact ht,post,seg⟩
  | cons z rs ih =>
    rw [route]
    obtain ⟨t,ht,s1⟩ := st.read cur hs
    obtain ⟨u,hu,s2⟩ := st.query cur ht
    unfold finish
    apply Completed.prepend _ s1
    apply Completed.prepend _ s2
    by_cases h1 : z.extra ≤ z.row.limit
    · rw [ite_eq_left h1] at hu ⊢
      obtain ⟨v,hv,s3⟩ := st.multiply cur h1 hu
      apply Completed.prepend _ s3
      by_cases h2 : z.used + z.request < cap
      · rw [ite_eq_left h2] at hv ⊢
        obtain ⟨w,hw,s4⟩ := st.minimum cur h2 hv
        apply Completed.prepend _ s4
        by_cases h3 : z.allotted+7 < cap
        · rw [ite_eq_left h3] at hw ⊢
          obtain ⟨x,hx,s5⟩ := st.add hp h3 hw
          apply Completed.prepend _ s5
          by_cases h4 : pos+z.space < cap
          · rw [ite_eq_left h4] at hx ⊢
            obtain ⟨y,hy,s6⟩ := st.turn hx
            exact (ih cur.next h4 hy).prepend s6
          · rw [ite_eq_right h4] at hx ⊢
            exact st.fail hx (failAt z pos rs (by omega))
        · rw [ite_eq_right h3] at hw ⊢
          exact st.fail hw (failAt z pos rs (failRound h3))
      · rw [ite_eq_right h2] at hv ⊢
        exact st.fail hv (failAt z pos rs (failSum h2))
    · rw [ite_eq_right h1] at hu ⊢
      exact st.fail hu (failAt z pos rs (failProduct h1 cur.valid))

theorem Steps.run (st : Steps m a isa B) (he : Entry m a) (hs : B.start s) :
    ∃ t, B.done (status a.need) t ∧ result m a (status a.need) (B.mem t) ∧
      (∀ q, ¬Writable a q → B.mem t q = m q) ∧ B.segment s t (path a isa) := by
  obtain ⟨u,hu,seg⟩ := st.init hs
  have lim : a.fixed < cap := he.fixedEq ▸ SaturatingSub.u64At_lt m _
  obtain ⟨t,ht,o,w⟩ := (st.rows he.start lim hu).prepend seg
  change Output m a a.need (B.mem t) at o
  refine ⟨t,ht,?_,?_,w⟩
  · unfold result status cap
    unfold Output cap at o
    split
    · rename_i hp
      rw [ite_eq_left hp] at o
      exact ⟨rfl,o.1⟩
    · rename_i hp
      rw [ite_eq_right hp] at o
      exact ⟨rfl,fun _ _ => congrFun o _⟩
  · unfold Output at o
    split at o
    · exact o.2
    · exact fun _ _ => congrFun o _


end Lantern.Reference.StateCopySize
