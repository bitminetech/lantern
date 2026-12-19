import LanternProofs.StateRelocationBackend

namespace Lantern.Proofs.BeaconStateCopy

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Part Cursor required tableBytes spaceAtLeast lower cap byteIn)

set_option maxHeartbeats 2600000
set_option maxRecDepth 20000

variable {m b c d : Memory} {a : Args} {pos i j k n h p : Nat} {z : Part} {rs : List Part}

open StateCopySize (Scan failAt failSum failRound failProduct)
open Lantern.Proofs.StoreCopy (Moved)
variable {S : Type} {s : S} {isa : Isa} {ns : List Nat}

variable {B : Backend S}

theorem Steps.sum (st : Steps m a isa B) (sb : Stable m a b) (cur : Cursor m a.plan h (z::rs))
    (v : Scan m a.plan z i ns) (hs : B.scan b h pos z i ns.length s) :
    ∃ t, B.amount b h pos z t ∧ B.segment s t (visit isa a z i ns) := by
  induction ns generalizing s i with
  | nil =>
    have h := v.sum
    rw [List.sum_nil,Nat.add_zero] at h
    exact st.last sb h hs
  | cons n ns ih =>
    obtain ⟨t,ht,seg⟩ := st.more sb cur v hs
    obtain ⟨u,hu,endSeg⟩ := ih v.next ht
    exact ⟨u,hu,B.chain seg endSeg⟩

theorem Steps.read (st : Steps m a isa B) (sb : Stable m a b) (cur : Cursor m a.plan h (z::rs))
    (hs : B.row b h pos s) :
    ∃ t, B.amount b h pos z t ∧ B.segment s t (prepare isa a h z) := by
  obtain ⟨t,ht,seg⟩ := st.load sb cur hs
  unfold prepare
  split
  · rename_i hz
    obtain ⟨u,hu,s1⟩ := st.beginScan sb cur hz ht
    obtain ⟨v,hv,s2⟩ := st.sum sb cur (Scan.start cur.valid hz) hu
    exact ⟨v,hv,B.chain seg (B.chain s1 s2)⟩
  · rename_i hz
    obtain ⟨u,hu,s1⟩ := st.simple sb cur hz ht
    exact ⟨u,hu,B.chain seg s1⟩

def Completed (B : Backend S) (m b : Memory) (a : Args) (pos : Nat) (rs : List Part)
    (s : S) (l : List Tick) :=
  ∃ t, B.done (status a.need a.capacity) t ∧ Stable m a (B.mem t) ∧
    (a.need ≤ a.capacity → Done m b (B.mem t) a pos rs) ∧ B.segment s t l

theorem Completed.prepend {u : S} {xs ys : List Tick}
    (c : Completed B m b a pos rs u ys) (seg : B.segment s u xs) :
    Completed B m b a pos rs s (xs++ys) := by
  obtain ⟨t,ht,o,final,w⟩ := c
  exact ⟨t,ht,o,final,B.chain seg w⟩

theorem Steps.fail (st : Steps m a isa B) (he : Entry m a) (pl : Place m a h pos rs)
    (sc : Stable m a c) (hs : B.failed c s) (bad : cap ≤ required pos rs) :
    Completed B m b a pos rs s (overflow isa) := by
  obtain ⟨t,ht,mem,w⟩ := st.error sc hs
  rw [pl.finalSize] at bad
  have := capLt he
  exact ⟨t,by rw [status,ite_eq_left bad];exact ht,mem.symm ▸ sc,fun h => False.elim (by omega),w⟩

theorem Steps.rows (st : Steps m a isa B) (he : Entry m a) (sb : Stable m a b)
    (pl : Place m a h pos rs) (hp : pos < cap) (hs : B.row b h pos s) :
    Completed B m b a pos rs s (route isa a h pos rs) := by
  induction rs generalizing s b h pos with
  | nil =>
    obtain ⟨t,ht,eq,seg⟩ := st.report sb pl.cur hp hs
    have sz : pos = a.need := pl.finalSize
    rw [sz] at ht
    exact ⟨t,ht,by rw [eq];exact sb,fun _ => by rw [eq];exact doneNil ..,seg⟩
  | cons z rs ih =>
    rw [route,List.append_assoc]
    have cur := pl.cur
    obtain ⟨t,ht,s1⟩ := st.read sb cur hs
    obtain ⟨c,t',ht',sc,upd,sm⟩ := st.move sb pl hp ht
    obtain ⟨u,hu,s2⟩ := st.query sc cur ht'
    unfold finish
    apply Completed.prepend _ s1
    apply Completed.prepend _ sm
    apply Completed.prepend _ s2
    by_cases h1 : z.extra ≤ z.row.limit
    · rw [ite_eq_left h1] at hu ⊢
      obtain ⟨v,hv,s3⟩ := st.multiply sc cur h1 hu
      apply Completed.prepend _ s3
      by_cases h2 : z.used + z.request < cap
      · rw [ite_eq_left h2] at hv ⊢
        obtain ⟨w,hw,s4⟩ := st.minimum sc cur h2 hv
        apply Completed.prepend _ s4
        by_cases h3 : z.allotted+7 < cap
        · rw [ite_eq_left h3] at hw ⊢
          obtain ⟨x,hx,s5⟩ := st.add sc hp h3 hw
          apply Completed.prepend _ s5
          by_cases h4 : pos+z.space < cap
          · rw [ite_eq_left h4] at hx ⊢
            obtain ⟨y,hy,s6⟩ := st.turn sc hx
            obtain ⟨f,hf,sf,fin,seg⟩ := ih sc pl.next h4 hy
            exact ⟨f,hf,sf,fun ok => (fin ok).cons pl
              (upd (by have := pl.covers;omega)),B.chain s6 seg⟩
          · rw [ite_eq_right h4] at hx ⊢
            exact st.fail he pl sc hx (failAt z pos rs (by omega))
        · rw [ite_eq_right h3] at hw ⊢
          exact st.fail he pl sc hw (failAt z pos rs (failRound h3))
      · rw [ite_eq_right h2] at hv ⊢
        exact st.fail he pl sc hv (failAt z pos rs (failSum h2))
    · rw [ite_eq_right h1] at hu ⊢
      exact st.fail he pl sc hu (failAt z pos rs (failProduct h1 cur.valid))

theorem Steps.run (st : Steps m a isa B) (he : Entry m a) (hs : B.start s) :
    ∃ t, B.done (status a.need a.capacity) t ∧
      result m a (status a.need a.capacity) (B.mem t) ∧
      Stable m a (B.mem t) ∧ B.segment s t (path a isa) := by
  obtain ⟨b,u,hu,sb,mv,seg⟩ := st.init hs
  have lim : a.fixed < cap := he.layout.fixedEq ▸ SaturatingSub.u64At_lt m _
  obtain ⟨t,ht,sf,fin,w⟩ := st.rows he sb (initial he) lim hu
  refine ⟨t,ht,⟨rfl,sf.capacity he,fun h => complete (mv ?_) (fin h)⟩,sf,B.chain seg w⟩
  exact Nat.le_trans (lower a.fixed a.parts) h

end Lantern.Proofs.BeaconStateCopy
