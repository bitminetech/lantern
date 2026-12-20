import LanternProofs.StorePrune.Plan

namespace Lantern.Reference.StorePrune
open Lantern.Models
open Lantern.Reference.GetCommitteeCountPerSlot (Before Stored sameRead)
open Lantern.Reference.GetCurrentStoreEpoch (u64At_lt)
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {m b c d : Memory} {a : Args} {i j k f p n x : Nat} {q : Address}
inductive Outcome where
  | success
  | unknown
  | short

def Outcome.status : Outcome → Nat
  | .success => Status.OK
  | .unknown => Status.INVALID_UNKNOWN_BLOCK
  | .short => Status.BUFFER_TOO_SMALL

/-- Each predicate identifies a concrete program point and its live registers.
A segment includes the architectural observations, permitted footprints and
a bound on the number of retired instructions. -/
structure Backend (S : Type) where
  mem : S → Memory
  segment : S → S → List Chunk → Nat → Prop
  empty : ∀ s, segment s s [] 0
  join : ∀ {s t u xs ys i j}, segment s t xs i → segment t u ys j → segment s u (xs++ys) (i+j)
  relax : ∀ {s t xs i j}, segment s t xs i → i ≤ j → segment s t xs j
  start : S → Prop
  prepare : S → Prop
  scan : Nat → S → Prop
  hit : Nat → S → Prop
  marking : Nat → Nat → S → Prop
  copying : Nat → Nat → S → Prop
  voting : Nat → Nat → S → Prop
  done : Outcome → S → Prop

variable {S : Type} {B : Backend S} {s t u : S} {xs ys : List Chunk}

structure Steps (m : Memory) (a : Args) (B : Backend S) : Prop where
  gate : ∀ {s}, B.start s → ∃ t,
    (if required a ≤ a.room then B.prepare t else B.done .short t) ∧
    B.segment s t [.capacityTest] 16 ∧ Unchanged m (B.mem t) a
  prepare : ∀ {s}, required a ≤ a.room → B.prepare s → Unchanged m (B.mem s) a →
    ∃ t, B.scan a.blocks t ∧ B.segment s t [.prepare] 20 ∧ B.mem t = B.mem s
  scan : ∀ {s i}, i < a.blocks → B.scan (i+1) s → Unchanged m (B.mem s) a →
    ∃ t, (if root m a i = finalized m a then B.hit i t else B.scan i t) ∧
      B.segment s t [.scan i (matched m a i)] 18 ∧ B.mem t = B.mem s
  absent : ∀ {s}, B.scan 0 s →
    ∃ t, B.done .unknown t ∧ B.segment s t [.absent] 3 ∧ B.mem t = B.mem s
  startIndex : ∀ {s f}, f < a.blocks → B.hit f s →
    ∃ t, B.marking f 0 t ∧ B.segment s t [.initialize] 2 ∧ B.mem t = B.mem s
  markOne : ∀ {s f i}, required a ≤ a.room → f < a.blocks → i < a.blocks →
    B.marking f i s → Mapping m (B.mem s) a f i →
    ∃ t, B.marking f (i+1) t ∧ B.segment s t [mark m a f i] 25 ∧
      Stored (B.mem s) (B.mem t) (cell a i) 8 (remap m a f i)
  beginCopy : ∀ {s f}, f < a.blocks → B.marking f a.blocks s →
    ∃ t, B.copying f f t ∧ B.segment s t [.beginCopy] 3 ∧ B.mem t = B.mem s
  skip : ∀ {s f i}, required a ≤ a.room → f ≤ i → i < a.blocks →
    B.copying f i s → Rows m (B.mem s) a f i → keep m a f i = false →
    ∃ t, B.copying f (i+1) t ∧ B.segment s t [.skip i] 469 ∧ B.mem t = B.mem s
  relocate : ∀ {s f i}, required a ≤ a.room → f ≤ i → i < a.blocks →
    B.copying f i s → Rows m (B.mem s) a f i → keep m a f i →
    ∃ t c d, B.copying f (i+1) t ∧
      B.segment s t [.relocate i f (rank m a f i) (parent m a i) (payloadParent m a i)] 469 ∧
      Moved (B.mem s) c a i (rank m a f i) ∧
      Stored c d (row a (rank m a f i)+80) 8 (parentIndex m a f i) ∧
      Stored d (B.mem t) (row a (rank m a f i)+264) 8 (payloadIndex m a f i)
  beginVotes : ∀ {s f}, f < a.blocks → B.copying f a.blocks s → Rows m (B.mem s) a f a.blocks →
    ∃ t, B.voting f 0 t ∧ B.segment s t [.beginVotes] 6 ∧ B.mem t = B.mem s
  vote : ∀ {s f i}, required a ≤ a.room → i < a.validators →
    B.voting f i s → Votes m (B.mem s) a f i →
    ∃ t, B.voting f (i+1) t ∧ B.segment s t [.vote i (latest m a i)] 16 ∧
      if latest m a i < a.blocks then
        Stored (B.mem s) (B.mem t) (voter a i+8) 8 (remap m a f (latest m a i))
      else B.mem t = B.mem s
  publish : ∀ {s f}, required a ≤ a.room → B.voting f a.validators s →
    ∃ t, B.done .success t ∧ B.segment s t [.publish] 4 ∧
      Stored (B.mem s) (B.mem t) (a.store+272) 8 (rank m a f a.blocks)

attribute [local irreducible] root finalized matched keep rank

theorem Steps.searchAll (st : Steps m a B) (hi : i ≤ a.blocks)
    (h : B.scan i s) (mem : Unchanged m (B.mem s) a) :
    ∃ t, (match find m a i with | none => B.done .unknown t | some f => B.hit f t) ∧
      B.segment s t (search m a i) (3+18*i) ∧ Unchanged m (B.mem t) a := by
  induction i generalizing s with
  | zero =>
    obtain ⟨t,ht,seg,eq⟩ := st.absent h
    exact ⟨t,ht,seg,eq.symm ▸ mem⟩
  | succ i ih =>
    obtain ⟨t,ht,seg,eq⟩ := st.scan hi h mem
    have mt : Unchanged m (B.mem t) a := by rw [eq];exact mem
    rw [search,find]
    by_cases hit : root m a i = finalized m a
    · simp only [ite_eq_left hit] at ht ⊢
      exact ⟨t,ht,B.relax seg (by omega),mt⟩
    · simp only [ite_eq_right hit] at ht ⊢
      obtain ⟨u,hu,su,mu⟩ := ih (by omega) ht mt
      exact ⟨u,hu,B.relax (B.join seg su) (by omega),mu⟩

theorem Steps.markAll (st : Steps m a B) (he : Entry m a) (ok : required a ≤ a.room)
    (hf : f < a.blocks) (hi : i+n = a.blocks)
    (h : B.marking f i s) (inv : Mapping m (B.mem s) a f i) :
    ∃ t, B.marking f a.blocks t ∧ B.segment s t (series (mark m a f) n i) (25*n) ∧
      Mapping m (B.mem t) a f a.blocks := by
  induction n generalizing i s with
  | zero => rw [Nat.add_zero] at hi;subst i;exact ⟨s,h,B.empty s,inv⟩
  | succ n ih =>
    obtain ⟨t,ht,seg,w⟩ := st.markOne ok hf (by omega) h inv
    obtain ⟨u,hu,su,mu⟩ := ih (by omega) ht (inv.append he ok (by omega) w)
    exact ⟨u,hu,B.relax (B.join seg su) (by omega),mu⟩

theorem Steps.moveOne (st : Steps m a B) (he : Entry m a) (ok : required a ≤ a.room)
    (lo : f ≤ i) (hi : i < a.blocks) (h : B.copying f i s) (inv : Rows m (B.mem s) a f i) :
    ∃ t, B.copying f (i+1) t ∧ B.segment s t [move m a f i] 469 ∧ Rows m (B.mem t) a f (i+1) := by
  unfold move
  split
  next live =>
    obtain ⟨t,c,d,ht,seg,copy,w₁,w₂⟩ := st.relocate ok lo hi h inv live
    exact ⟨t,ht,seg,inv.move he ok hi live copy w₁ w₂⟩
  next dead =>
    have no : keep m a f i = false := by simpa using dead
    obtain ⟨t,ht,seg,eq⟩ := st.skip ok lo hi h inv no
    exact ⟨t,ht,seg,by rw [eq];exact inv.skip no⟩

theorem Steps.moveAll (st : Steps m a B) (he : Entry m a) (ok : required a ≤ a.room)
    (lo : f ≤ i) (hi : i+n = a.blocks) (h : B.copying f i s) (inv : Rows m (B.mem s) a f i) :
    ∃ t, B.copying f a.blocks t ∧ B.segment s t (series (move m a f) n i) (469*n) ∧
      Rows m (B.mem t) a f a.blocks := by
  induction n generalizing i s with
  | zero => rw [Nat.add_zero] at hi;subst i;exact ⟨s,h,B.empty s,inv⟩
  | succ n ih =>
    obtain ⟨t,ht,seg,mt⟩ := st.moveOne he ok lo (by omega) h inv
    obtain ⟨u,hu,su,mu⟩ := ih (by omega) (by omega) ht mt
    exact ⟨u,hu,B.relax (B.join seg su) (by omega),mu⟩

theorem Steps.voteAll (st : Steps m a B) (he : Entry m a) (ok : required a ≤ a.room)
    (hi : i+n = a.validators) (h : B.voting f i s) (inv : Votes m (B.mem s) a f i) :
    ∃ t, B.voting f a.validators t ∧
      B.segment s t (series (fun j => .vote j (latest m a j)) n i) (16*n) ∧
      Votes m (B.mem t) a f a.validators := by
  induction n generalizing i s with
  | zero => rw [Nat.add_zero] at hi;subst i;exact ⟨s,h,B.empty s,inv⟩
  | succ n ih =>
    obtain ⟨t,ht,seg,w⟩ := st.vote ok (by omega) h inv
    have mt : Votes m (B.mem t) a f (i+1) := by
      split at w
      · exact inv.advance he ok (by omega) w.away w.value
      · rw [w];exact inv.skip he ok (by omega) (by omega)
    obtain ⟨u,hu,su,mu⟩ := ih (by omega) ht mt
    exact ⟨u,hu,B.relax (B.join seg su) (by omega),mu⟩

end Lantern.Reference.StorePrune
