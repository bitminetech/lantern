import LanternProofs.StorePrune.Backend

namespace Lantern.Reference.StorePrune
open Lantern.Models
open Lantern.Reference.GetCommitteeCountPerSlot (Before Stored sameRead)
open Lantern.Reference.GetCurrentStoreEpoch (u64At_lt)
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {m b c d : Memory} {a : Args} {i j k f p n x : Nat} {q : Address}
variable {S : Type} {B : Backend S} {s : S}

theorem Steps.success (st : Steps m a B) (he : Entry m a) (ok : required a ≤ a.room)
    (hf : f < a.blocks) (h : B.hit f s) (mem : Unchanged m (B.mem s) a) :
    ∃ t, B.done .success t ∧ B.segment s t (successPath m a f) (15+494*a.blocks+16*a.validators) ∧
      Compact m (B.mem t) a f := by
  obtain ⟨s1,h1,l1,b1⟩ := st.startIndex hf h
  have start : Mapping m (B.mem s1) a f 0 := by
    rw [b1];exact Mapping.start (fun q hq => mem q (.inl hq))
  obtain ⟨s2,h2,l2,b2⟩ := st.markAll he ok hf (n:=a.blocks) (by omega) h1 start
  obtain ⟨s3,h3,l3,b3⟩ := st.beginCopy hf h2
  have rows : Rows m (B.mem s3) a f f := by rw [b3];exact Rows.start he hf b2
  obtain ⟨s4,h4,l4,b4⟩ := st.moveAll he ok (Nat.le_refl _) (n:=a.blocks-f) (by omega) h3 rows
  obtain ⟨s5,h5,l5,b5⟩ := st.beginVotes hf h4 b4
  have votes : Votes m (B.mem s5) a f 0 := by rw [b5];exact Votes.start b4
  obtain ⟨s6,h6,l6,b6⟩ := st.voteAll he ok (n:=a.validators) (by omega) h5 votes
  obtain ⟨t,ht,l7,w⟩ := st.publish ok h6
  have all := B.join (B.join (B.join (B.join (B.join (B.join l1 l2) l3) l4) l5) l6) l7
  exact ⟨t,ht,B.relax all (by omega),b6.publish he w⟩

theorem Steps.execute (st : Steps m a B) (he : Entry m a) (h : B.start s) :
    ∃ t exit, B.done exit t ∧ B.segment s t (path m a) (budget a - 40) ∧
      result m a exit.status (B.mem t) ∧
      (exit.status ≠ 0 → Unchanged m (B.mem t) a) := by
  obtain ⟨s1,h1,l1,b1⟩ := st.gate h
  unfold path result budget
  by_cases ok : required a ≤ a.room
  · simp only [ite_eq_left ok] at h1 ⊢
    obtain ⟨s2,h2,l2,b2⟩ := st.prepare ok h1 b1
    obtain ⟨s3,h3,l3,b3⟩ := st.searchAll (Nat.le_refl _) h2 (by rw [b2];exact b1)
    cases hf : find m a a.blocks with
    | none =>
      rw [hf] at h3
      exact ⟨s3,.unknown,h3,B.relax (B.join l1 (B.join (B.join l2 l3) (B.empty s3))) (by omega),
        ⟨rfl,b3⟩,fun _ => b3⟩
    | some f =>
      rw [hf] at h3
      obtain ⟨t,ht,done,compact⟩ := st.success he ok (found hf).1 h3 b3
      exact ⟨t,.success,ht,B.relax (B.join l1 (B.join (B.join l2 l3) done)) (by omega),
        ⟨rfl,compact⟩,fun bad => (bad rfl).elim⟩
  · simp only [ite_eq_right ok] at h1 ⊢
    exact ⟨s1,.short,h1,B.relax (B.join l1 (B.empty s1)) (by omega),⟨rfl,b1⟩,fun _ => b1⟩

end Lantern.Reference.StorePrune
