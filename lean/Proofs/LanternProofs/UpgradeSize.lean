import LanternReference.SaturatingSub
import LanternProofs.UpgradeSize.Backend

namespace Lantern.Reference.UpgradeSize
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c : Memory} {i j k n p h pos q : Nat} {z : Part} {rs : List Part} {ns : List Nat}

variable {S : Type} {s : S} {isa : Isa} {B : Backend S}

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

theorem Steps.publish (st : Steps m a isa B) (hp : pos < cap) (hs : B.publishAt pos s) :
    Completed B m a pos s (success isa a) := by
  obtain ⟨t,ht,post,seg⟩ := st.report hp hs
  exact ⟨t,by rw [status,ite_eq_left hp];exact ht,post,seg⟩

theorem Steps.scan (st : Steps m a isa B) (hn : i+n = a.count)
    (hp : pos < cap) (hs : B.scan pos i n s) :
    Completed B m a (pos + a.rest i n) s (loop isa a pos i n) := by
  induction n generalizing s i pos with
  | zero =>
    obtain ⟨t,ht,seg⟩ := st.last hs
    rw [loop,show a.rest i 0 = 0 by simp [Args.rest],Nat.add_zero]
    exact (st.publish hp ht).prepend seg
  | succ n ih =>
    obtain ⟨t,ht,seg⟩ := st.more hn hp hs
    rw [loop,restStep]
    apply Completed.prepend _ seg
    by_cases good : plus a i pos < cap
    · rw [ite_eq_left good] at ht ⊢
      obtain ⟨u,hu,step⟩ := st.advanceScan ht
      exact (ih (by omega) good hu).prepend step
    · rw [ite_eq_right good] at ht ⊢
      exact st.fail ht (Nat.le_trans (Nat.le_of_not_lt good) (Nat.le_add_right _ _))

theorem Steps.complete (st : Steps m a isa B) (he : Entry m a) (cur : Cursor m a h [])
    (hp : pos < cap) (hs : B.row h pos s) :
    Completed B m a (pos+a.rest 0 a.count) s (finalSteps isa a h pos) := by
  obtain ⟨t,ht,seg⟩ := st.selectList cur hs
  unfold finalSteps
  apply Completed.prepend _ seg
  by_cases eq : a.field = 0
  · rw [ite_eq_left eq] at ht ⊢
    rw [he.source.empty eq,show a.rest 0 0 = 0 by simp [Args.rest],Nat.add_zero]
    exact st.publish hp ht
  · rw [ite_eq_right eq] at ht ⊢
    obtain ⟨u,hu,step⟩ := st.beginScan cur eq ht
    exact (st.scan (by omega) hp hu).prepend step

theorem Steps.rows (st : Steps m a isa B) (he : Entry m a) (cur : Cursor m a h rs)
    (hp : pos < cap) (hs : B.row h pos s) :
    Completed B m a (required pos rs + a.rest 0 a.count) s (route isa a h pos rs) := by
  induction rs generalizing s h pos with
  | nil => exact st.complete he cur hp hs
  | cons z rs ih =>
    rw [route]
    obtain ⟨t,ht,s1⟩ := st.load cur hs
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
            exact st.fail hx (Nat.le_trans (failAt z pos rs (by omega)) (Nat.le_add_right _ _))
        · rw [ite_eq_right h3] at hw ⊢
          exact st.fail hw (Nat.le_trans (failAt z pos rs (failRound h3)) (Nat.le_add_right _ _))
      · rw [ite_eq_right h2] at hv ⊢
        exact st.fail hv (Nat.le_trans (failAt z pos rs (failSum h2)) (Nat.le_add_right _ _))
    · rw [ite_eq_right h1] at hu ⊢
      exact st.fail hu (Nat.le_trans (failAt z pos rs (failProduct h1 cur.valid)) (Nat.le_add_right _ _))

theorem Steps.run (st : Steps m a isa B) (he : Entry m a) (hs : B.start s) :
    ∃ t, B.done (status a.need) t ∧ result m a (status a.need) (B.mem t) ∧
      (∀ q, ¬Writable a q → B.mem t q = m q) ∧ B.segment s t (path a isa) := by
  obtain ⟨u,hu,seg⟩ := st.init hs
  have lim : a.fixed < cap := he.fixedEq ▸ SaturatingSub.u64At_lt m _
  obtain ⟨t,ht,o,w⟩ := (st.rows he he.start lim hu).prepend seg
  change Output m a a.need (B.mem t) at o
  refine ⟨t,ht,?_,?_,w⟩
  · unfold result status cap
    rw [ref_eq he]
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


end Lantern.Reference.UpgradeSize
