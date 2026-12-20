import LanternProofs.AttestationScore.Route

namespace Lantern.Reference.AttestationScore
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c : Memory} {i j k n p h pos q : Nat} {ns : List Nat}

variable {S : Type} {isa : Isa}

def Completed (B : Backend S) (m : Memory) (a : Args) (s : S) (r : Answer) (l : List Tick) :=
  ∃ t, B.done r t ∧
    (∀ v, r.value = some v → v < cap ∧ HoldsU64 (B.mem t) a.out v) ∧
    (r.status ≠ 0 → ∀ x, Writable a x → B.mem t x = m x) ∧
    (∀ q, ¬Writable a q → B.mem t q = m q) ∧ B.segment s t l

variable {B : Backend S} {s : S} {w : Nat}

theorem Completed.prepend {u : S} {xs ys : List Tick} {ans : Answer}
    (c : Completed B m a u ans ys) (seg : B.segment s u xs) : Completed B m a s ans (xs++ys) := by
  obtain ⟨t,ht,out,rb,fr,run⟩ := c
  exact ⟨t,ht,out,rb,fr,B.chain seg run⟩

theorem Steps.runOverflow (st : Steps m a isa B) (h : B.overflow s) :
    Completed B m a s .overflow (ticksOverflow isa) := by
  obtain ⟨t,ht,seg,eq⟩ := st.overflow h
  exact ⟨t,ht,(fun v hv => by cases hv),fun _ q _ => congrFun eq q,fun q _ => congrFun eq q,seg⟩

theorem Steps.runUnknown (st : Steps m a isa B) (h : B.unknown s) :
    Completed B m a s .unknown (ticksUnknown isa) := by
  obtain ⟨t,ht,seg,eq⟩ := st.unknown h
  exact ⟨t,ht,(fun v hv => by cases hv),fun _ q _ => congrFun eq q,fun q _ => congrFun eq q,seg⟩



theorem Steps.runVoters (st : Steps m a isa B) (he : Entry m a)
    (hi : i+n = a.validators) (h : B.vtest i n w s) :
    Completed B m a s (tally m a n i w) (votersPath m a isa n i w) := by
  induction n generalizing i w s with
  | zero =>
    obtain ⟨t,ht,x⟩ := st.vtest hi h
    simp only [ite_true] at ht
    obtain ⟨u,hu,y⟩ := st.finalTest ht
    rw [votersPath,tally,finish]
    apply Completed.prepend _ x
    apply Completed.prepend _ y
    by_cases ok : w < cap
    · simp only [ite_eq_left ok] at hu ⊢
      obtain ⟨v,hv,z,pub,fr⟩ := st.publish ok hu
      refine ⟨v,hv,?_,fun bad => False.elim (bad rfl),fr,z⟩
      intro b hb
      cases hb
      exact ⟨ok,pub⟩
    · simp only [ite_eq_right ok] at hu ⊢
      exact st.runOverflow hu
  | succ n ih =>
    have nextRow {u v} (hu : B.nextV i n v u) :
        Completed B m a u (tally m a n (i+1) v) (ticksNextV isa ++ votersPath m a isa n (i+1) v) := by
      obtain ⟨t,ht,x⟩ := st.nextV (by omega) hu
      exact (ih (by omega) ht).prepend x
    obtain ⟨t,ht,x⟩ := st.vtest hi h
    simp only [ite_eq_right (Nat.succ_ne_zero n),Nat.add_sub_cancel] at ht
    obtain ⟨u,hu,y⟩ := st.runVote he (by omega) ht
    rw [tally,votersPath]
    apply Completed.prepend _ x
    apply Completed.prepend _ y
    cases v : vote m a i with
    | none =>
      rw [v] at hu
      exact st.runUnknown hu
    | some b =>
      rw [v] at hu
      cases b with
      | false => exact nextRow hu
      | true =>
        obtain ⟨r,hr,z⟩ := st.addWeight (by omega) hu
        apply Completed.prepend _ z
        by_cases fit : subtotal w + balance m a i < cap
        · simp only [ite_eq_left fit] at hr ⊢
          exact nextRow hr
        · simp only [ite_eq_right fit] at hr ⊢
          obtain ⟨f,hf,c⟩ := st.carry (by omega) fit hr
          exact (nextRow hf).prepend c

theorem Steps.run (st : Steps m a isa B) (he : Entry m a) (hs : B.start s) :
    ∃ t, B.done (ref m a) t ∧ result m a (ref m a).status (B.mem t) ∧
      (∀ q, ¬Writable a q → B.mem t q = m q) ∧ B.segment s t (path m a isa) := by
  obtain ⟨u,hu,x⟩ := st.start hs
  obtain ⟨v,hv,y⟩ := st.initRows hu
  obtain ⟨r,hr,z⟩ := st.initSum hv
  obtain ⟨t,ht,out,rb,fr,seg⟩ := st.runVoters he (Nat.zero_add _) hr
  exact ⟨t,ht,⟨rfl,out,rb⟩,fr,B.chain x (B.chain y (B.chain z seg))⟩

end Lantern.Reference.AttestationScore
