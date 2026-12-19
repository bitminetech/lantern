import LanternProofs.SlotsRoom.Backend

namespace Lantern.Reference.SlotsRoom
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c : Memory} {i j k n p h pos q : Nat} {z : Part} {rs : List Part} {ns : List Nat}

variable {S : Type} {s : S} {isa : Isa} {B : Backend S} {steps left : Nat}

def Completed (B : Backend S) (m : Memory) (a : Args) (s : S) (l : List Tick) :=
  ∃ t, B.done (status a) t ∧ result m a (status a) (B.mem t) ∧
    (∀ q, ¬Writable a q → B.mem t q = m q) ∧ B.segment s t l

theorem Completed.prepend {u : S} {xs ys : List Tick}
    (c : Completed B m a u ys) (seg : B.segment s u xs) : Completed B m a s (xs++ys) := by
  obtain ⟨t,ht,o,fr,w⟩ := c
  exact ⟨t,ht,o,fr,B.chain seg w⟩

theorem Steps.reject (st : Steps m a isa B) (hs : B.failed s) (bad : ¬enough a) :
    Completed B m a s (fail isa) := by
  obtain ⟨t,ht,mem,w⟩ := st.error hs
  refine ⟨t,?_,?_,by rw [mem];intros;rfl,w⟩
  · rw [status,ite_eq_right bad];exact ht
  · rw [result,ite_eq_right bad,status,ite_eq_right bad,mem]
    exact ⟨rfl,fun _ _ => rfl⟩

theorem Steps.publish (st : Steps m a isa B) (hs : B.publishAt s) (ok : enough a) :
    Completed B m a s (SlotsRoom.report a isa) := by
  obtain ⟨t,ht,post,seg⟩ := st.report hs
  refine ⟨t,?_,?_,post.2,seg⟩
  · rw [status,ite_eq_left ok];exact ht
  · rw [result,ite_eq_left ok,status,ite_eq_left ok];exact ⟨rfl,post.1⟩

theorem Steps.walk (st : Steps m a isa B) (w : Walk m a p ns) (hl : left < cap)
    (fit : enough a ↔ ns.sum ≤ left) (hs : B.scanning p ns.length left s) :
    Completed B m a s (scan a isa p left ns) := by
  induction ns generalizing s p left with
  | nil =>
    obtain ⟨t,ht,seg⟩ := st.empty hs
    exact (st.publish ht (fit.mpr (Nat.zero_le _))).prepend seg
  | cons n ns ih =>
    obtain ⟨u,hu,x⟩ := st.more w hs
    obtain ⟨v,hv,y⟩ := st.item w hl hu
    rw [List.sum_cons] at fit
    rw [scan]
    apply Completed.prepend _ x
    apply Completed.prepend _ y
    by_cases ok : n ≤ left
    · rw [ite_eq_left ok] at hv ⊢
      obtain ⟨t,ht,z⟩ := st.next ok hv
      exact (ih w.next (by omega) (fit.trans (by omega)) ht).prepend z
    · rw [ite_eq_right ok] at hv ⊢
      exact st.reject hv (fun h => by have := fit.mp h;omega)

theorem Steps.pendingRun (st : Steps m a isa B) (he : Entry m a) (cur : Cursor m a h [])
    (fit : enough a ↔ (a.epochs ≠ 0 → a.prev ≠ 0 → a.sizes.sum ≤ a.current-a.prior))
    (hs : B.epochAt h s) : Completed B m a s (move a isa h) := by
  obtain ⟨u,hu,x⟩ := st.epoch hs
  unfold move
  apply Completed.prepend _ x
  by_cases zero : a.epochs = 0
  · rw [ite_eq_left zero] at hu ⊢
    exact st.publish hu (fit.mpr (fun ne => False.elim (ne zero)))
  rw [ite_eq_right zero] at hu ⊢
  obtain ⟨v,hv,y⟩ := st.prior cur hu
  apply Completed.prepend _ y
  by_cases none : a.prev = 0
  · rw [ite_eq_left none] at hv ⊢
    exact st.publish hv (fit.mpr (fun _ ne => False.elim (ne none)))
  rw [ite_eq_right none] at hv ⊢
  have pending := he.pending none
  obtain ⟨t,ht,z⟩ := st.beginScan pending hv
  exact (st.walk (pending.start he) (pending.roomLt he)
    ⟨fun h => fit.mp h zero none,fun h => fit.mpr (fun _ _ => h)⟩ ht).prepend z

def Remaining (a : Args) := a.need ≤ a.available ∧
  (a.epochs ≠ 0 → a.prev ≠ 0 → a.sizes.sum ≤ a.current-a.prior)

theorem Steps.parts (st : Steps m a isa B) (he : Entry m a) (cur : Cursor m a h rs)
    (bound : steps < cap)
    (rest : rooms a.epochs steps rs → rooms a.epochs a.batches a.parts)
    (fit : enough a ↔ rooms a.epochs steps rs ∧ Remaining a) (hs : B.row h steps s) :
    Completed B m a s (check a isa h steps rs) := by
  induction rs generalizing steps h s with
  | nil =>
    obtain ⟨u,hu,x⟩ := st.stop cur hs
    obtain ⟨v,hv,y⟩ := st.registry cur hu
    obtain ⟨t,ht,z⟩ := st.scratch cur (needLt he (rest True.intro)) hv
    rw [check]
    apply Completed.prepend _ x
    apply Completed.prepend _ y
    apply Completed.prepend _ z
    by_cases ok : a.need ≤ a.available
    · rw [ite_eq_left ok] at ht ⊢
      exact st.pendingRun he cur (fit.trans (by simp [rooms,Remaining,ok])) ht
    · rw [ite_eq_right ok] at ht ⊢
      exact st.reject ht (fun g => ok (fit.mp g).2.1)
  | cons z rs ih =>
    obtain ⟨u,hu,p1⟩ := st.field cur hs
    obtain ⟨v,hv,p2⟩ := st.limit cur bound hu
    rw [check]
    apply Completed.prepend _ p1
    apply Completed.prepend _ p2
    rw [rooms,capacityTest cur.valid he] at fit
    by_cases ok : steps ≤ z.row.limit
    · rw [ite_eq_left ok] at hv ⊢
      obtain ⟨x,hx,p3⟩ := st.endOfPart cur hv
      obtain ⟨y,hy,p4⟩ := st.used cur hx
      obtain ⟨w,hw,p5⟩ := st.growth cur ok hy
      apply Completed.prepend _ p3
      apply Completed.prepend _ p4
      apply Completed.prepend _ p5
      by_cases good : steps*z.row.growth ≤ z.free
      · rw [ite_eq_left good] at hw ⊢
        obtain ⟨t,ht,p6⟩ := st.turn hw
        exact (ih cur.next he.epochsLt (fun r => rest ⟨good,r⟩)
          (fit.trans (by simp [ok,good])) ht).prepend p6
      · rw [ite_eq_right good] at hw ⊢
        exact st.reject hw (fun g => good (fit.mp g).1.1.2)
    · rw [ite_eq_right ok] at hv ⊢
      exact st.reject hv (fun g => ok (fit.mp g).1.1.1)

theorem Steps.run (st : Steps m a isa B) (he : Entry m a) (hs : B.start s) :
    Completed B m a s (path a isa) := by
  obtain ⟨u,hu,x⟩ := st.init hs
  unfold path
  apply Completed.prepend _ x
  by_cases ok : a.floor ≤ a.available
  · rw [ite_eq_left ok] at hu ⊢
    obtain ⟨v,hv,y⟩ := st.epochs hu
    obtain ⟨t,ht,z⟩ := st.batches hv
    have fit : enough a ↔ rooms a.epochs a.batches a.parts ∧ Remaining a := by
      have mx : max a.floor a.need ≤ a.available ↔ a.need ≤ a.available := by omega
      simp only [enough,mx,Remaining]
      exact and_left_comm
    exact ((st.parts he he.start he.batchesLt id fit ht).prepend z).prepend y
  · rw [ite_eq_right ok] at hu ⊢
    exact st.reject hu (fun g => ok (by have := g.1;omega))

end Lantern.Reference.SlotsRoom
